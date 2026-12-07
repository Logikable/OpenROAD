// SPDX-License-Identifier: BSD-3-Clause
// Copyright (c) 2018-2025, The OpenROAD Authors

#include <algorithm>
#include <array>
#include <atomic>
#include <cmath>
#include <condition_variable>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <limits>
#include <memory>
#include <mutex>
#include <numeric>
#include <ranges>
#include <utility>
#include <vector>

#include "DataType.h"
#include "FastRoute.h"
#include "odb/db.h"
#include "sta/MinMax.hh"
#include "utl/Logger.h"
#include "utl/ThreadPool.h"

namespace grt {

using utl::GRT;

void Maze3DScratch::resetRegion(const int x1,
                                const int x2,
                                const int y1,
                                const int y2)
{
  region_x1 = x1;
  region_x2 = x2;
  region_y1 = y1;
  region_y2 = y2;
  region_width = x2 - x1 + 1;
  region_area = region_width * (y2 - y1 + 1);
  const int total = region_area * num_layers;
  if (nodes.size() < static_cast<size_t>(total)) {
    nodes.resize(total);
    corr_edge.resize(total);
  }
  if (++cur_stamp == 0) {
    cur_stamp = 1;
    for (Maze3DNode& node : nodes) {
      node.stamp = 0;
    }
  }
  src_heap.clear();
  dest_heap.clear();
}

namespace {

inline void seedMaze3DNode(const int idx,
                           const uint16_t cur_stamp,
                           Maze3DNode* const nodes,
                           MinHeap3D& src_heap)
{
  Maze3DNode& node = nodes[idx];
  node.stamp = cur_stamp;
  node.d1 = 0;
  node.path_len = 0;
  node.dir = Direction::Origin;
  src_heap.pushSeed(idx, nodes);
}

inline void relaxNeighbor3D(const int nbr_idx,
                            const float tmp,
                            const int tmp_int,
                            const int path_len,
                            const Direction dir,
                            const uint16_t cur_stamp,
                            Maze3DNode* const nodes,
                            MinHeap3D& src_heap)
{
  Maze3DNode& node = nodes[nbr_idx];
  const bool is_new = node.stamp != cur_stamp;
  if (!is_new && node.d1 <= tmp) {
    return;
  }
  node.stamp = cur_stamp;
  node.d1 = tmp_int;
  node.path_len = path_len;
  node.dir = dir;
  if (is_new) {
    src_heap.insert(nbr_idx, tmp_int, nodes);
  } else {
    src_heap.decreaseKey(nbr_idx, tmp_int, nodes);
  }
}

}  // namespace

void FastRouteCore::addNeighborPoints(const int netID,
                                      const int n1,
                                      const int n2,
                                      const bool is_src,
                                      Maze3DScratch& scratch)
{
  const auto& treeedges = sttrees_[netID].edges;
  const auto& treenodes = sttrees_[netID].nodes;

  const int x1 = treenodes[n1].x;
  const int y1 = treenodes[n1].y;

  Maze3DNode* const nodes = scratch.nodes.data();
  const uint16_t cur_stamp = scratch.cur_stamp;
  int* corr_edge_base = scratch.corr_edge.data();
  MinHeap3D& src_heap = scratch.src_heap;
  std::vector<int>& dest_heap = scratch.dest_heap;

  const int numNodes = sttrees_[netID].num_nodes();
  // Reuse scratch buffers instead of allocating per call (mirrors the
  // maze2D visited_2D_/queue_2D_ pattern). heapVisited must start all-false;
  // heapQueue is written before read so only its size matters.
  scratch.visited.assign(numNodes, false);
  scratch.queue.resize(numNodes);
  std::vector<bool>& heapVisited = scratch.visited;
  std::vector<int>& heapQueue = scratch.queue;

  int queuehead = 0;
  int queuetail = 0;

  int nt = treenodes[n1].stackAlias;

  // add n1 into heap
  for (int l = treenodes[nt].botL; l <= treenodes[nt].topL; l++) {
    const int idx = scratch.localIndex(l, y1, x1);
    if (is_src) {
      seedMaze3DNode(idx, cur_stamp, nodes, src_heap);
    } else {
      dest_heap.push_back(idx);
    }
    heapVisited[n1] = true;
  }

  // add n1 into the heapQueue
  heapQueue[queuetail] = n1;
  queuetail++;

  // loop to find all the edges in subtree
  while (queuetail > queuehead) {
    // get cur node from the queuehead
    const int cur = heapQueue[queuehead];
    queuehead++;
    heapVisited[cur] = true;
    const int nbrCount = treenodes[cur].nbr_count;
    for (int i = 0; i < nbrCount; i++) {
      const int nbr = treenodes[cur].nbr[i];
      const int edge = treenodes[cur].edge[i];
      if (nbr == n2) {
        continue;
      }
      if (heapVisited[nbr]) {
        continue;
      }
      // put all the grids of the adjacent tree edges into heap
      if (treeedges[edge].route.routelen > 0) {
        // not a degraded edge
        // put nbr into heap if in enlarged region
        const int nbrX = treenodes[nbr].x;
        const int nbrY = treenodes[nbr].y;
        if (scratch.inRegion(nbrX, nbrY)) {
          nt = treenodes[nbr].stackAlias;
          for (int l = treenodes[nt].botL; l <= treenodes[nt].topL; l++) {
            const int idx = scratch.localIndex(l, nbrY, nbrX);
            if (is_src) {
              seedMaze3DNode(idx, cur_stamp, nodes, src_heap);
            } else {
              dest_heap.push_back(idx);
            }
            corr_edge_base[idx] = edge;
          }
        }

        // the coordinates of two end nodes of the edge

        const Route* route = &(treeedges[edge].route);
        if (route->type == RouteType::MazeRoute) {
          for (int j = 1; j < route->routelen; j++) {
            // don't put edge_n1 and edge_n2 into heap
            const GPoint3D& pt = route->grids[j];

            if (scratch.inRegion(pt.x, pt.y)) {
              const int idx = scratch.localIndex(pt.layer, pt.y, pt.x);
              if (is_src) {
                seedMaze3DNode(idx, cur_stamp, nodes, src_heap);
              } else {
                dest_heap.push_back(idx);
              }
              corr_edge_base[idx] = edge;
            }
          }

        }  // if MazeRoute
      }  // if not a degraded edge (len>0)

      // add the neighbor of cur node into heapQueue
      heapQueue[queuetail] = nbr;
      queuetail++;

    }  // loop i (neigbors for cur node)
  }  // while heapQueue is not empty
}

void FastRouteCore::setupHeap3D(int netID, int edgeID, Maze3DScratch& scratch)
{
  const auto& treeedges = sttrees_[netID].edges;
  const auto& treenodes = sttrees_[netID].nodes;

  const int num_terminals = sttrees_[netID].num_terminals;

  const int n1 = treeedges[edgeID].n1;
  const int n2 = treeedges[edgeID].n2;
  const int x1 = treenodes[n1].x;
  const int y1 = treenodes[n1].y;
  const int x2 = treenodes[n2].x;
  const int y2 = treenodes[n2].y;

  scratch.src_heap.clear();
  scratch.dest_heap.clear();

  if (num_terminals == 2) {  // 2-pin net
    const int node1_alias = treenodes[n1].stackAlias;
    const int node2_alias = treenodes[n2].stackAlias;

    const int pin_idx1 = sttrees_[netID].node_to_pin_idx[node1_alias];
    const int pin_idx2 = sttrees_[netID].node_to_pin_idx[node2_alias];

    const int node1_access_layer = nets_[netID]->getPinL()[pin_idx1];
    const int node2_access_layer = nets_[netID]->getPinL()[pin_idx2];

    const int idx1 = scratch.localIndex(node1_access_layer, y1, x1);
    const int idx2 = scratch.localIndex(node2_access_layer, y2, x2);

    seedMaze3DNode(
        idx1, scratch.cur_stamp, scratch.nodes.data(), scratch.src_heap);
    scratch.dest_heap.push_back(idx2);
  } else {  // net with more than 2 pins
    // find all the grids on tree edges in subtree t1 (connecting to n1) and put
    // them into src_heap
    addNeighborPoints(netID, n1, n2, /*is_src=*/true, scratch);

    // find all the grids on tree edges in subtree t2 (connecting
    // to n2) and put them into dest_heap
    addNeighborPoints(netID, n2, n1, /*is_src=*/false, scratch);
  }  // net with more than two pins
}

void FastRouteCore::newUpdateNodeLayers(std::vector<TreeNode>& treenodes,
                                        const int edgeID,
                                        const int n1,
                                        const int lastL)
{
  const int con = treenodes[n1].conCNT;

  treenodes[n1].heights[con] = lastL;
  treenodes[n1].eID[con] = edgeID;
  treenodes[n1].conCNT++;
  if (treenodes[n1].topL < lastL) {
    treenodes[n1].topL = lastL;
    treenodes[n1].hID = edgeID;
  }
  if (treenodes[n1].botL > lastL) {
    treenodes[n1].botL = lastL;
    treenodes[n1].lID = edgeID;
  }
}

int FastRouteCore::copyGrids3D(std::vector<TreeNode>& treenodes,
                               int n1,
                               int n2,
                               std::vector<TreeEdge>& treeedges,
                               int edge_n1n2,
                               std::vector<GPoint3D>& grids_n1n2)
{
  const int16_t n1x = treenodes[n1].x;
  const int16_t n1y = treenodes[n1].y;
  const int16_t n1l = treenodes[n1].botL;
  const int routelen = treeedges[edge_n1n2].route.routelen;

  if (routelen > 0) {
    grids_n1n2.reserve(routelen + 1);
  }

  int cnt = 0;
  if (treeedges[edge_n1n2].n1 == n1) {  // n1 is the first node of (n1, n2)
    if (treeedges[edge_n1n2].route.routelen > 0) {
      for (int i = 0; i <= treeedges[edge_n1n2].route.routelen; i++) {
        grids_n1n2.push_back({treeedges[edge_n1n2].route.grids[i].x,
                              treeedges[edge_n1n2].route.grids[i].y,
                              treeedges[edge_n1n2].route.grids[i].layer});
        cnt++;
      }
    }  // MazeRoute
    else
    // NoRoute
    {
      grids_n1n2.push_back({n1x, n1y, n1l});
      cnt++;
    }
  }  // if n1 is the first node of (n1, n2)
  else  // n2 is the first node of (n1, n2)
  {
    if (treeedges[edge_n1n2].route.routelen > 0) {
      for (int i = treeedges[edge_n1n2].route.routelen; i >= 0; i--) {
        grids_n1n2.push_back({treeedges[edge_n1n2].route.grids[i].x,
                              treeedges[edge_n1n2].route.grids[i].y,
                              treeedges[edge_n1n2].route.grids[i].layer});
        cnt++;
      }
    }  // MazeRoute
    else  // NoRoute
    {
      grids_n1n2.push_back({n1x, n1y, n1l});
      cnt++;
    }  // MazeRoute
  }

  return cnt;
}

void FastRouteCore::updateRouteType13D(int netID,
                                       std::vector<TreeNode>& treenodes,
                                       int n1,
                                       int A1,
                                       int A2,
                                       int E1x,
                                       int E1y,
                                       std::vector<TreeEdge>& treeedges,
                                       int edge_n1A1,
                                       int edge_n1A2)
{
  std::vector<GPoint3D> grids_n1A1;
  std::vector<GPoint3D> grids_n1A2;

  // copy all the grids on (n1, A1) and (n2, A2) to tmp arrays, and keep the
  // grids order A1->n1->A2 copy (n1, A1)
  const int cnt_n1A1
      = copyGrids3D(treenodes, A1, n1, treeedges, edge_n1A1, grids_n1A1);

  // copy (n1, A2)
  const int cnt_n1A2
      = copyGrids3D(treenodes, n1, A2, treeedges, edge_n1A2, grids_n1A2);

  if (cnt_n1A1 == 1) {
    logger_->error(
        GRT, 187, "In 3D maze routing, type 1 node shift, cnt_n1A1 is 1.");
  }

  int E1_pos1 = -1;
  for (int i = 0; i < cnt_n1A1; i++) {
    if (grids_n1A1[i].x == E1x && grids_n1A1[i].y == E1y)  // reach the E1
    {
      E1_pos1 = i;
      break;
    }
  }

  if (E1_pos1 == -1) {
    logger_->error(GRT, 171, "Invalid index for position ({}, {}).", E1x, E1y);
  }

  int E1_pos2 = 0;
  for (int i = cnt_n1A1 - 1; i >= 0; i--) {
    if (grids_n1A1[i].x == E1x && grids_n1A1[i].y == E1y)  // reach the E1
    {
      E1_pos2 = i;
      break;
    }
  }

  // reallocate memory for route.gridsX and route.gridsY
  if (treeedges[edge_n1A1].route.type == RouteType::MazeRoute
      && treeedges[edge_n1A1].route.routelen > 0) {
    treeedges[edge_n1A1].route.grids.clear();
  }
  treeedges[edge_n1A1].route.grids.resize(E1_pos1 + 1);

  const int A1x = treenodes[A1].x;
  const int A1y = treenodes[A1].y;
  const int A2x = treenodes[A2].x;
  const int A2y = treenodes[A2].y;

  if (A1x <= E1x) {
    int cnt = 0;
    for (int i = 0; i <= E1_pos1; i++) {
      treeedges[edge_n1A1].route.grids[cnt] = grids_n1A1[i];
      cnt++;
    }
    treeedges[edge_n1A1].n1 = A1;
    treeedges[edge_n1A1].n2 = n1;
  } else {
    int cnt = 0;
    for (int i = E1_pos1; i >= 0; i--) {
      treeedges[edge_n1A1].route.grids[cnt] = grids_n1A1[i];
      cnt++;
    }
    treeedges[edge_n1A1].n1 = n1;
    treeedges[edge_n1A1].n2 = A1;
  }
  treeedges[edge_n1A1].len = abs(A1x - E1x) + abs(A1y - E1y);

  treeedges[edge_n1A1].route.type = RouteType::MazeRoute;
  treeedges[edge_n1A1].route.routelen = E1_pos1;

  // reallocate memory for route.gridsX and route.gridsY
  if (treeedges[edge_n1A2].route.type == RouteType::MazeRoute
      && treeedges[edge_n1A2].route.routelen > 0) {
    treeedges[edge_n1A2].route.grids.clear();
  }

  if (cnt_n1A2 > 1) {
    treeedges[edge_n1A2].route.grids.resize(
        cnt_n1A1 + cnt_n1A2 - E1_pos2 - 1
        + abs(grids_n1A1[cnt_n1A1 - 1].layer - grids_n1A2[0].layer));
  } else {
    treeedges[edge_n1A2].route.grids.resize(cnt_n1A1 + cnt_n1A2 - E1_pos2 - 1);
  }

  int cnt;
  if (E1x <= A2x) {
    cnt = 0;
    for (int i = E1_pos2; i < cnt_n1A1; i++) {
      treeedges[edge_n1A2].route.grids[cnt] = grids_n1A1[i];
      cnt++;
    }
    if (cnt_n1A2 > 1) {
      if (grids_n1A1[cnt_n1A1 - 1].layer > grids_n1A2[0].layer) {
        for (int16_t l = grids_n1A1[cnt_n1A1 - 1].layer - 1;
             l >= grids_n1A2[0].layer;
             l--) {
          treeedges[edge_n1A2].route.grids[cnt]
              = {grids_n1A2[0].x, grids_n1A2[0].y, l};
          cnt++;
        }
      } else if (grids_n1A1[cnt_n1A1 - 1].layer < grids_n1A2[0].layer) {
        for (int16_t l = grids_n1A1[cnt_n1A1 - 1].layer + 1;
             l <= grids_n1A2[0].layer;
             l++) {
          treeedges[edge_n1A2].route.grids[cnt]
              = {grids_n1A2[0].x, grids_n1A2[0].y, l};
          cnt++;
        }
      }
    }

    for (int i = 1; i < cnt_n1A2; i++)  // 0 is n1 again, so no repeat
    {
      treeedges[edge_n1A2].route.grids[cnt] = grids_n1A2[i];
      cnt++;
    }
    treeedges[edge_n1A2].n1 = n1;
    treeedges[edge_n1A2].n2 = A2;
  } else {
    cnt = 0;
    for (int i = cnt_n1A2 - 1; i >= 1; i--)  // 0 is n1 again, so no repeat
    {
      treeedges[edge_n1A2].route.grids[cnt] = grids_n1A2[i];
      cnt++;
    }

    if (cnt_n1A2 > 1) {
      if (grids_n1A1[cnt_n1A1 - 1].layer > grids_n1A2[0].layer) {
        for (int16_t l = grids_n1A2[0].layer;
             l < grids_n1A1[cnt_n1A1 - 1].layer;
             l++) {
          treeedges[edge_n1A2].route.grids[cnt]
              = {grids_n1A2[0].x, grids_n1A2[0].y, l};
          cnt++;
        }
      } else if (grids_n1A1[cnt_n1A1 - 1].layer < grids_n1A2[0].layer) {
        for (int16_t l = grids_n1A2[0].layer;
             l > grids_n1A1[cnt_n1A1 - 1].layer;
             l--) {
          treeedges[edge_n1A2].route.grids[cnt]
              = {grids_n1A2[0].x, grids_n1A2[0].y, l};
          cnt++;
        }
      }
    }
    for (int i = cnt_n1A1 - 1; i >= E1_pos2; i--) {
      treeedges[edge_n1A2].route.grids[cnt] = grids_n1A1[i];
      cnt++;
    }
    treeedges[edge_n1A2].n1 = A2;
    treeedges[edge_n1A2].n2 = n1;
  }
  treeedges[edge_n1A2].route.type = RouteType::MazeRoute;
  treeedges[edge_n1A2].route.routelen = cnt - 1;
  treeedges[edge_n1A2].len = abs(A2x - E1x) + abs(A2y - E1y);

  treenodes[n1].x = E1x;
  treenodes[n1].y = E1y;
}

void FastRouteCore::updateRouteType23D(int netID,
                                       std::vector<TreeNode>& treenodes,
                                       int n1,
                                       int A1,
                                       int A2,
                                       int C1,
                                       int C2,
                                       int E1x,
                                       int E1y,
                                       std::vector<TreeEdge>& treeedges,
                                       int edge_n1A1,
                                       int edge_n1A2,
                                       int edge_C1C2)
{
  int cnt;
  std::vector<GPoint3D> grids_n1A1;
  std::vector<GPoint3D> grids_n1A2;
  std::vector<GPoint3D> grids_C1C2;

  const int A1x = treenodes[A1].x;
  const int A1y = treenodes[A1].y;
  const int A2x = treenodes[A2].x;
  const int A2y = treenodes[A2].y;
  const int C1x = treenodes[C1].x;
  const int C1y = treenodes[C1].y;
  const int C2x = treenodes[C2].x;
  const int C2y = treenodes[C2].y;

  const int edge_n1C1 = edge_n1A1;
  const int edge_n1C2 = edge_n1A2;
  const int edge_A1A2 = edge_C1C2;

  // copy (A1, n1)
  const int cnt_n1A1
      = copyGrids3D(treenodes, A1, n1, treeedges, edge_n1A1, grids_n1A1);

  // copy (n1, A2)
  const int cnt_n1A2
      = copyGrids3D(treenodes, n1, A2, treeedges, edge_n1A2, grids_n1A2);

  // copy all the grids on (C1, C2) to gridsX_C1C2[] and gridsY_C1C2[]
  const int cnt_C1C2
      = copyGrids3D(treenodes, C1, C2, treeedges, edge_C1C2, grids_C1C2);

  // combine grids on original (A1, n1) and (n1, A2) to new (A1, A2)
  // allocate memory for gridsX[] and gridsY[] of edge_A1A2
  if (treeedges[edge_A1A2].route.type == RouteType::MazeRoute) {
    treeedges[edge_A1A2].route.grids.clear();
  }
  int len_A1A2 = cnt_n1A1 + cnt_n1A2 - 1;

  if (len_A1A2 == 1) {
    treeedges[edge_A1A2].route.routelen = len_A1A2 - 1;
    treeedges[edge_A1A2].len = abs(A1x - A2x) + abs(A1y - A2y);
  } else {
    int extraLen = 0;
    if (cnt_n1A1 > 1 && cnt_n1A2 > 1) {
      extraLen = abs(grids_n1A1[cnt_n1A1 - 1].layer - grids_n1A2[0].layer);
      len_A1A2 += extraLen;
    }
    treeedges[edge_A1A2].route.grids.resize(len_A1A2);
    treeedges[edge_A1A2].route.routelen = len_A1A2 - 1;
    treeedges[edge_A1A2].len = abs(A1x - A2x) + abs(A1y - A2y);

    cnt = 0;
    int startIND = 0;

    if (cnt_n1A1 > 1) {
      startIND = 1;
      for (int i = 0; i < cnt_n1A1; i++) {
        treeedges[edge_A1A2].route.grids[cnt] = grids_n1A1[i];
        cnt++;
      }
    }

    if (extraLen > 0) {
      if (grids_n1A1[cnt_n1A1 - 1].layer < grids_n1A2[0].layer) {
        for (int16_t i = grids_n1A1[cnt_n1A1 - 1].layer + 1;
             i <= grids_n1A2[0].layer;
             i++) {
          treeedges[edge_A1A2].route.grids[cnt]
              = {grids_n1A2[0].x, grids_n1A2[0].y, i};
          cnt++;
        }
      } else {
        for (int16_t i = grids_n1A1[cnt_n1A1 - 1].layer - 1;
             i >= grids_n1A2[1].layer;
             i--) {
          treeedges[edge_A1A2].route.grids[cnt]
              = {grids_n1A2[0].x, grids_n1A2[0].y, i};
          cnt++;
        }
      }
    }

    for (int i = startIND; i < cnt_n1A2; i++)  // do not repeat point n1
    {
      treeedges[edge_A1A2].route.grids[cnt] = grids_n1A2[i];
      cnt++;
    }
  }

  if (cnt_C1C2 == 1) {
    debugPrint(
        logger_, utl::GRT, "maze_3d", 1, "Shift to 0 length edge, type2.");
  }

  // find the index of E1 in (C1, C2)
  int E1_pos1 = -1;
  for (int i = 0; i < cnt_C1C2; i++) {
    if (grids_C1C2[i].x == E1x && grids_C1C2[i].y == E1y) {
      E1_pos1 = i;
      break;
    }
  }

  int E1_pos2 = -1;

  for (int i = cnt_C1C2 - 1; i >= 0; i--) {
    if (grids_C1C2[i].x == E1x && grids_C1C2[i].y == E1y) {
      E1_pos2 = i;
      break;
    }
  }

  if (E1_pos2 == -1) {
    logger_->error(GRT, 172, "Invalid index for position ({}, {}).", E1x, E1y);
  }

  // allocate memory for gridsX[] and gridsY[] of edge_n1C1 and edge_n1C2
  if (treeedges[edge_n1C1].route.type == RouteType::MazeRoute
      && treeedges[edge_n1C1].route.routelen > 0) {
    treeedges[edge_n1C1].route.grids.clear();
  }
  const int len_n1C1 = E1_pos1 + 1;

  treeedges[edge_n1C1].route.grids.resize(len_n1C1);
  treeedges[edge_n1C1].route.routelen = len_n1C1 - 1;
  treeedges[edge_n1C1].len = abs(C1x - E1x) + abs(C1y - E1y);

  if (treeedges[edge_n1C2].route.type == RouteType::MazeRoute
      && treeedges[edge_n1C2].route.routelen > 0) {
    treeedges[edge_n1C2].route.grids.clear();
  }
  const int len_n1C2 = cnt_C1C2 - E1_pos2;

  treeedges[edge_n1C2].route.grids.resize(len_n1C2);
  treeedges[edge_n1C2].route.routelen = len_n1C2 - 1;
  treeedges[edge_n1C2].len = abs(C2x - E1x) + abs(C2y - E1y);

  // split original (C1, C2) to (C1, n1) and (n1, C2)
  for (int i = 0; i <= E1_pos1; i++) {
    treeedges[edge_n1C1].route.grids[i] = grids_C1C2[i];
  }

  cnt = 0;
  for (int i = E1_pos2; i < cnt_C1C2; i++) {
    treeedges[edge_n1C2].route.grids[cnt] = grids_C1C2[i];
    cnt++;
  }
}

// Resistance-aware cost calculation
float FastRouteCore::getMazeRouteCost3D(const int net_id,
                                        const int from_layer,
                                        const int to_layer,
                                        const int from_x,
                                        const int from_y,
                                        const int to_x,
                                        const int to_y,
                                        const bool is_via)
{
  FrNet* net = nets_[net_id];
  float base_cost = 1.0;

  if (is_via) {
    // Via transition cost
    base_cost = via_cost_;
    const int via_resistance_cost = getViaCost(from_layer, to_layer);

    return base_cost + via_resistance_cost;
  }

  // Wire segment cost
  const float length = abs(to_x - from_x) + abs(to_y - from_y);
  const float wire_resistance_cost
      = getWireCost(from_layer, length * tile_size_, net);

  return base_cost + wire_resistance_cost;
}

Maze3DNetEnvelope FastRouteCore::computeMaze3DNetEnvelope(
    const StTree& tree,
    const int expand,
    const int ripupTHlb,
    const int ripupTHub) const
{
  Maze3DNetEnvelope envelope;
  if (x_grid_ <= 0 || y_grid_ <= 0) {
    return envelope;
  }
  int max_expand = 0;
  for (const TreeEdge& edge : tree.edges) {
    if (edge.len > ripupTHlb && edge.len < ripupTHub) {
      envelope.active = true;
      max_expand = std::max(max_expand, std::min(expand, edge.route.routelen));
    }
  }
  if (!envelope.active) {
    return envelope;
  }
  int min_x = x_grid_ - 1;
  int max_x = 0;
  int min_y = y_grid_ - 1;
  int max_y = 0;
  for (const auto& node : tree.nodes) {
    min_x = std::min<int>(min_x, node.x);
    max_x = std::max<int>(max_x, node.x);
    min_y = std::min<int>(min_y, node.y);
    max_y = std::max<int>(max_y, node.y);
  }
  for (const auto& edge : tree.edges) {
    for (const auto& pt : edge.route.grids) {
      min_x = std::min<int>(min_x, pt.x);
      max_x = std::max<int>(max_x, pt.x);
      min_y = std::min<int>(min_y, pt.y);
      max_y = std::max<int>(max_y, pt.y);
    }
  }
  if (min_x > max_x || min_y > max_y) {
    envelope.active = false;
    return envelope;
  }
  // Tight envelope: exact for 2-pin single-edge nets (max_expand),
  // optimistic pad for multi-pin nets; escapes roll back to exact replay.
  const bool two_pin_single_edge
      = tree.num_terminals == 2 && tree.edges.size() == 1;
  const int64_t max_dim = std::max(x_grid_, y_grid_);
  const int pad = static_cast<int>(std::min<int64_t>(
      max_dim,
      two_pin_single_edge
          ? static_cast<int64_t>(max_expand)
          : static_cast<int64_t>(std::min(expand, max_expand + 4)) + 1));
  envelope.x1 = std::max(0, min_x - pad);
  envelope.x2 = std::min(x_grid_ - 1, max_x + pad);
  envelope.y1 = std::max(0, min_y - pad);
  envelope.y2 = std::min(y_grid_ - 1, max_y + pad);
  return envelope;
}

void FastRouteCore::rollbackMaze3DUpdates(
    const std::vector<PendingGraphUpdate>& updates)
{
  for (const PendingGraphUpdate& update : std::views::reverse(updates)) {
    auto& edge = update.vertical
                     ? v_edges_3D_[update.layer][update.y][update.x]
                     : h_edges_3D_[update.layer][update.y][update.x];
    edge.usage -= update.delta_3d;
  }
}

Maze3DDag FastRouteCore::buildMaze3DDag(const std::vector<int>& active,
                                        const int w_start,
                                        const int w_len,
                                        const int expand,
                                        const int ripupTHlb,
                                        const int ripupTHub) const
{
  constexpr int kMaze3DCoarseGrid = 512;
  constexpr int kEstimatedDagEdgesPerNet = 4;

  Maze3DDag dag;
  dag.in_degree = std::vector<std::atomic<int>>(w_len);
  dag.adj_head.assign(w_len + 1, 0);
  dag.envelopes.resize(w_len);

  const int gx = std::min(kMaze3DCoarseGrid, x_grid_);
  const int gy = std::min(kMaze3DCoarseGrid, y_grid_);
  std::vector<int> last_owner(static_cast<size_t>(gx) * gy, -1);
  std::vector<int> seen_stamp(w_len, -1);
  std::vector<int> out_count(w_len, 0);
  std::vector<std::pair<int, int>> raw_edges;
  raw_edges.reserve(static_cast<size_t>(w_len) * kEstimatedDagEdgesPerNet);

  for (int i = 0; i < w_len; i++) {
    const Maze3DNetEnvelope env = computeMaze3DNetEnvelope(
        sttrees_[active[w_start + i]], expand, ripupTHlb, ripupTHub);
    dag.envelopes[i] = env;
    int in_degree = 0;
    if (env.active) {
      const int cx1 = std::min(gx - 1, env.x1 * gx / x_grid_);
      const int cx2 = std::min(gx - 1, env.x2 * gx / x_grid_);
      const int cy1 = std::min(gy - 1, env.y1 * gy / y_grid_);
      const int cy2 = std::min(gy - 1, env.y2 * gy / y_grid_);
      for (int cy = cy1; cy <= cy2; cy++) {
        int* const row = last_owner.data() + static_cast<size_t>(cy) * gx;
        for (int cx = cx1; cx <= cx2; cx++) {
          const int parent = row[cx];
          if (parent >= 0 && seen_stamp[parent] != i) {
            seen_stamp[parent] = i;
            raw_edges.emplace_back(parent, i);
            in_degree++;
            out_count[parent]++;
          }
          row[cx] = i;
        }
      }
    }
    dag.in_degree[i].store(in_degree, std::memory_order_relaxed);
    if (in_degree == 0) {
      dag.ready.push(i);
    }
  }
  for (int i = 0; i < w_len; i++) {
    dag.adj_head[i + 1] = dag.adj_head[i] + out_count[i];
  }
  std::vector<int> adj_cursor(dag.adj_head.begin(),
                              dag.adj_head.begin() + w_len);
  dag.adj_targets.resize(raw_edges.size());
  for (const auto& [parent, child] : raw_edges) {
    dag.adj_targets[adj_cursor[parent]++] = child;
  }
  return dag;
}

Maze3DViaCosts FastRouteCore::computeMaze3DViaCosts()
{
  Maze3DViaCosts costs;
  costs.down_default.assign(num_layers_, static_cast<float>(via_cost_));
  costs.up_default.assign(num_layers_, static_cast<float>(via_cost_));
  costs.down_res_aware.assign(num_layers_, 0.0f);
  costs.up_res_aware.assign(num_layers_, 0.0f);
  if (enable_resistance_aware_) {
    resistance_aware_ = true;
    for (int l = 0; l < num_layers_; l++) {
      if (l > 0) {
        costs.down_res_aware[l] = via_cost_ + getViaCost(l, l - 1);
      }
      if (l < num_layers_ - 1) {
        costs.up_res_aware[l] = via_cost_ + getViaCost(l, l + 1);
      }
    }
    if (num_layers_ > 0) {
      costs.default_wire_res = getTechLayer(0, false)->getResistance();
    }
  }
  return costs;
}

std::vector<int> FastRouteCore::collectActiveMaze3DNets(const int end_ind) const
{
  std::vector<int> active;
  active.reserve(end_ind);
  for (int order_index = 0; order_index < end_ind; order_index++) {
    const int net_id = tree_order_pv_[order_index].treeIndex;
    const FrNet* net = nets_[net_id];
    if (enable_resistance_aware_) {
      // Skip unconstrained non-clock nets (also excluded from res-aware in
      // updateSlacks) and, in initial GRT, nets with non-negative slack.
      const bool is_unconstrained_net
          = net->getSlack() == sta::INF && !net->isClock();
      if (is_unconstrained_net
          || (!is_incremental_grt_ && net->getSlack() >= 0)) {
        continue;
      }
    }
    active.push_back(net_id);
  }
  return active;
}

namespace {

constexpr int kMaze3DWindowSize = 16384;
constexpr int kInitialReadyReserve = 64;

struct NetUpdateSpan
{
  int worker_id = 0;
  int offset = 0;
  int count = 0;
};

struct Maze3DSchedulerState
{
  std::mutex mutex;
  std::condition_variable cv;
  int done_nets = 0;
  int waiters = 0;
  std::atomic<bool> escaped{false};
  std::atomic<int> first_escaped{std::numeric_limits<int>::max()};
};

void runMaze3DWorker(const int worker_id,
                     const int num_active,
                     Maze3DDag& dag,
                     Maze3DSchedulerState& sched,
                     Maze3DScratch& scratch,
                     std::vector<PendingGraphUpdate>& my_buf,
                     std::vector<NetUpdateSpan>& update_spans,
                     std::vector<uint8_t>& net_completed,
                     std::vector<uint8_t>& net_recovered,
                     const std::function<bool(int, Maze3DScratch&)>& route_net)
{
  scratch.pending_updates = &my_buf;
  scratch.check_guard_env = true;
  int done_idx = -1;
  std::vector<int> local_ready;
  local_ready.reserve(kInitialReadyReserve);

  while (true) {
    if (done_idx >= 0 && !sched.escaped.load(std::memory_order_acquire)) {
      local_ready.clear();
      for (int e = dag.adj_head[done_idx]; e < dag.adj_head[done_idx + 1];
           e++) {
        const int child = dag.adj_targets[e];
        if (dag.in_degree[child].fetch_sub(1, std::memory_order_acq_rel) == 1) {
          local_ready.push_back(child);
        }
      }
    }
    int next_idx = -1;
    {
      std::unique_lock<std::mutex> lock(sched.mutex);
      if (done_idx >= 0) {
        sched.done_nets++;
        for (const int child : local_ready) {
          dag.ready.push(child);
        }
        if (sched.waiters > 0
            && (sched.done_nets == num_active
                || sched.escaped.load(std::memory_order_relaxed))) {
          sched.cv.notify_all();
        } else if (sched.waiters > 0 && !local_ready.empty()) {
          const int wake = std::min<int>(sched.waiters, local_ready.size());
          for (int w = 0; w < wake; w++) {
            sched.cv.notify_one();
          }
        }
      }
      while (dag.ready.empty() && sched.done_nets < num_active
             && !sched.escaped.load(std::memory_order_relaxed)) {
        sched.waiters++;
        sched.cv.wait(lock);
        sched.waiters--;
      }
      if (sched.done_nets == num_active
          || sched.escaped.load(std::memory_order_relaxed)) {
        if (sched.waiters > 0) {
          sched.cv.notify_all();
        }
        break;
      }
      next_idx = dag.ready.top();
      dag.ready.pop();
    }
    done_idx = next_idx;
    const int offset = static_cast<int>(my_buf.size());
    scratch.envelope_escaped = false;
    const bool recovered = route_net(done_idx, scratch);
    update_spans[done_idx] = NetUpdateSpan{
        .worker_id = worker_id,
        .offset = offset,
        .count = static_cast<int>(my_buf.size()) - offset,
    };
    if (scratch.envelope_escaped) {
      int prev = sched.first_escaped.load(std::memory_order_relaxed);
      while (done_idx < prev
             && !sched.first_escaped.compare_exchange_weak(
                 prev, done_idx, std::memory_order_relaxed)) {
      }
      sched.escaped.store(true, std::memory_order_release);
      std::scoped_lock lock(sched.mutex);
      sched.cv.notify_all();
      break;
    }
    if (recovered) {
      net_recovered[done_idx] = 1;
    }
    net_completed[done_idx] = 1;
  }
  scratch.check_guard_env = false;
  scratch.envelope_escaped = false;
  scratch.pending_updates = nullptr;
}

}  // namespace

int FastRouteCore::runMaze3DParallel(const std::vector<int>& active,
                                     const int expand,
                                     const int ripupTHlb,
                                     const int ripupTHub,
                                     const int max_reroute_iter,
                                     const Maze3DViaCosts& via_costs,
                                     std::vector<Maze3DScratch>& scratches)
{
  const int num_active = static_cast<int>(active.size());
  const int workers = static_cast<int>(scratches.size());
  std::vector<std::vector<PendingGraphUpdate>> thread_pending(workers);
  if (!maze_3d_pool_ || maze_3d_pool_threads_ < workers - 1) {
    maze_3d_pool_ = std::make_unique<utl::ThreadPool>(workers - 1);
    maze_3d_pool_threads_ = workers - 1;
  }
  utl::ThreadPool& pool = *maze_3d_pool_;
  std::vector<utl::ThreadPoolFuture<void>> futures;
  futures.reserve(workers - 1);

  int total_recovered = 0;
  int total_windows = 0;
  int total_rollbacks = 0;
  int64_t sum_edges = 0;
  int64_t sum_crit_path = 0;
  int max_level_width_overall = 0;

  int cur_window_limit = kMaze3DWindowSize;
  bool force_serial_single = false;
  for (int w_start = 0; w_start < num_active;) {
    if (force_serial_single) {
      force_serial_single = false;
      scratches[0].check_guard_env = false;
      scratches[0].pending_updates = nullptr;
      bool recovered_edge = false;
      mazeRouteNet3D(active[w_start],
                     expand,
                     ripupTHlb,
                     ripupTHub,
                     max_reroute_iter,
                     via_costs,
                     scratches[0],
                     recovered_edge);
      if (recovered_edge) {
        total_recovered++;
      }
      w_start += 1;
      cur_window_limit = kMaze3DWindowSize;
      continue;
    }
    const int w_len = std::min(cur_window_limit, num_active - w_start);
    total_windows++;
    Maze3DDag dag
        = buildMaze3DDag(active, w_start, w_len, expand, ripupTHlb, ripupTHub);
    if (logger_->debugCheck(GRT, "maze_3d_dag", 1)) {
      std::vector<int> depth(w_len, 1);
      int max_depth = 0;
      for (int u = 0; u < w_len; u++) {
        max_depth = std::max(max_depth, depth[u]);
        for (int e = dag.adj_head[u]; e < dag.adj_head[u + 1]; e++) {
          const int v = dag.adj_targets[e];
          depth[v] = std::max(depth[v], depth[u] + 1);
        }
      }
      std::vector<int> level_width(max_depth + 1, 0);
      for (int d : depth) {
        max_level_width_overall
            = std::max(max_level_width_overall, ++level_width[d]);
      }
      sum_edges += static_cast<int64_t>(dag.adj_targets.size());
      sum_crit_path += max_depth;
    }

    for (auto& buf : thread_pending) {
      buf.clear();
    }
    std::vector<NetUpdateSpan> update_spans(w_len);
    std::vector<StTree> saved_trees(w_len);
    std::vector<uint8_t> net_started(w_len, 0);
    std::vector<uint8_t> net_completed(w_len, 0);
    std::vector<uint8_t> net_recovered(w_len, 0);
    Maze3DSchedulerState sched;

    auto route_net = [&](const int local_idx, Maze3DScratch& scratch) {
      const Maze3DNetEnvelope& env = dag.envelopes[local_idx];
      if (!env.active) {
        return false;
      }
      const int net_id = active[w_start + local_idx];
      saved_trees[local_idx] = sttrees_[net_id];
      net_started[local_idx] = 1;
      scratch.guard_x1 = env.x1;
      scratch.guard_x2 = env.x2;
      scratch.guard_y1 = env.y1;
      scratch.guard_y2 = env.y2;
      bool recovered_edge = false;
      mazeRouteNet3D(net_id,
                     expand,
                     ripupTHlb,
                     ripupTHub,
                     max_reroute_iter,
                     via_costs,
                     scratch,
                     recovered_edge);
      return recovered_edge;
    };

    futures.clear();
    for (int t = 0; t < workers - 1; t++) {
      futures.push_back(pool.submit([&, t] {
        runMaze3DWorker(t,
                        w_len,
                        dag,
                        sched,
                        scratches[t],
                        thread_pending[t],
                        update_spans,
                        net_completed,
                        net_recovered,
                        route_net);
      }));
    }
    runMaze3DWorker(workers - 1,
                    w_len,
                    dag,
                    sched,
                    scratches[workers - 1],
                    thread_pending[workers - 1],
                    update_spans,
                    net_completed,
                    net_recovered,
                    route_net);
    for (utl::ThreadPoolFuture<void>& future : futures) {
      future.get();
    }

    auto commit_prefix = [&](const int count) {
      if (count <= 0) {
        return;
      }
      if (overflow_3d_valid_) {
        for (int i = 0; i < count; i++) {
          const NetUpdateSpan& span = update_spans[i];
          const auto& buf = thread_pending[span.worker_id];
          for (int k = 0; k < span.count; k++) {
            const PendingGraphUpdate& update = buf[span.offset + k];
            auto& edge = update.vertical
                             ? v_edges_3D_[update.layer][update.y][update.x]
                             : h_edges_3D_[update.layer][update.y][update.x];
            edge.usage -= update.delta_3d;
          }
        }
        for (int i = 0; i < count; i++) {
          const NetUpdateSpan& span = update_spans[i];
          const auto& buf = thread_pending[span.worker_id];
          for (int k = 0; k < span.count; k++) {
            const PendingGraphUpdate& update = buf[span.offset + k];
            if (update.vertical) {
              graph2d_.updateUsageV(
                  update.x, update.y, update.net, update.delta);
              updateEdge3DUsage(update.x,
                                update.y,
                                update.layer,
                                EdgeDirection::Vertical,
                                update.delta_3d);
            } else {
              graph2d_.updateUsageH(
                  update.x, update.y, update.net, update.delta);
              updateEdge3DUsage(update.x,
                                update.y,
                                update.layer,
                                EdgeDirection::Horizontal,
                                update.delta_3d);
            }
          }
        }
      } else {
        for (int i = 0; i < count; i++) {
          const NetUpdateSpan& span = update_spans[i];
          const auto& buf = thread_pending[span.worker_id];
          for (int k = 0; k < span.count; k++) {
            const PendingGraphUpdate& update = buf[span.offset + k];
            if (update.vertical) {
              graph2d_.updateUsageV(
                  update.x, update.y, update.net, update.delta);
            } else {
              graph2d_.updateUsageH(
                  update.x, update.y, update.net, update.delta);
            }
            markCongestionTile(update.x, update.y);
          }
        }
      }
      for (int i = 0; i < count; i++) {
        if (net_recovered[i] != 0) {
          total_recovered++;
        }
      }
    };

    if (sched.escaped.load(std::memory_order_relaxed)) {
      total_rollbacks++;
      const int esc = std::min(
          w_len, sched.first_escaped.load(std::memory_order_relaxed));
      int keep_prefix = 0;
      while (keep_prefix < esc && net_completed[keep_prefix] != 0) {
        keep_prefix++;
      }
      // Roll back only nets at or after keep_prefix; completed nets in
      // [0, keep_prefix) observed exact serial state and stay committed.
      for (int i = w_len - 1; i >= keep_prefix; i--) {
        if (net_started[i] != 0) {
          const NetUpdateSpan& span = update_spans[i];
          const auto& buf = thread_pending[span.worker_id];
          for (int k = span.count - 1; k >= 0; k--) {
            const PendingGraphUpdate& update = buf[span.offset + k];
            auto& edge = update.vertical
                             ? v_edges_3D_[update.layer][update.y][update.x]
                             : h_edges_3D_[update.layer][update.y][update.x];
            edge.usage -= update.delta_3d;
          }
          sttrees_[active[w_start + i]] = std::move(saved_trees[i]);
        }
      }
      commit_prefix(keep_prefix);
      w_start += keep_prefix;
      if (keep_prefix < esc) {
        cur_window_limit = esc - keep_prefix;
      } else {
        force_serial_single = true;
      }
      continue;
    }

    commit_prefix(w_len);
    const bool was_prefix_before_escaper = cur_window_limit < kMaze3DWindowSize;
    w_start += w_len;
    cur_window_limit = kMaze3DWindowSize;
    if (was_prefix_before_escaper) {
      force_serial_single = true;
    }
  }

  if (logger_->debugCheck(GRT, "maze_3d_dag", 1)) {
    logger_->report(
        "Maze3D DAG: active={} windows={} rollbacks={} edges={} crit_path={} "
        "avg_width={:.2f} max_width={}",
        num_active,
        total_windows,
        total_rollbacks,
        sum_edges,
        sum_crit_path,
        sum_crit_path > 0 ? static_cast<double>(num_active) / sum_crit_path
                          : 0.0,
        max_level_width_overall);
  }
  last_maze3d_rollbacks_ = total_rollbacks;
  return total_recovered;
}

void FastRouteCore::mazeRouteMSMDOrder3D(const int expand,
                                         const int ripupTHlb,
                                         const int ripupTHub)
{
  last_maze3d_rollbacks_ = 0;
  constexpr int kLowDetourPenalty = 5;
  constexpr int kHighDetourPenalty = 15;
  constexpr int kMaxIncrementalRerouteIter = 5;

  if (enable_resistance_aware_) {
    updateSlacks();
    // Final maze route 3D call will increase nets percentage
    if (!is_fixed_nets_percentage_) {
      res_aware_nets_percentage_ = kFinalResAwareNetsPercentage;
    }
    netpinOrderInc();
    // More flexible during repair stages
    setDetourPenalty(is_incremental_grt_ ? kLowDetourPenalty
                                         : kHighDetourPenalty);
  }

  // Don't need to reroute every net during first GRT run, let it for the
  // incremental optimizations
  const int end_ind = enable_resistance_aware_ ? tree_order_pv_.size()
                                               : tree_order_pv_.size() * 0.9;
  const int max_reroute_iter = (is_incremental_grt_ && enable_resistance_aware_)
                                   ? kMaxIncrementalRerouteIter
                                   : 0;

  const Maze3DViaCosts via_costs = computeMaze3DViaCosts();
  resistance_aware_
      = (enable_resistance_aware_ && end_ind > 0)
            ? nets_[tree_order_pv_[end_ind - 1].treeIndex]->isResAware()
            : false;

  const std::vector<int> active = collectActiveMaze3DNets(end_ind);
  if (active.empty()) {
    return;
  }

  const int max_threads = debug_->isOn() ? 1 : std::max(1, num_threads_);
  const int workers = std::min<int>(
      max_threads, std::max<int>(1, static_cast<int>(active.size()) / 2));

  int recovered_nets = 0;
  if (workers == 1) {
    Maze3DScratch& scratch = maze_3d_scratch_;
    scratch.num_layers = num_layers_;
    scratch.wire_step_cost.resize(num_layers_);
    for (const int net_id : active) {
      bool recovered_edge = false;
      mazeRouteNet3D(net_id,
                     expand,
                     ripupTHlb,
                     ripupTHub,
                     max_reroute_iter,
                     via_costs,
                     scratch,
                     recovered_edge);
      if (recovered_edge) {
        recovered_nets++;
      }
    }
  } else {
    std::vector<Maze3DScratch> scratches(workers);
    for (Maze3DScratch& scratch : scratches) {
      scratch.num_layers = num_layers_;
      scratch.wire_step_cost.resize(num_layers_);
    }
    recovered_nets = runMaze3DParallel(active,
                                       expand,
                                       ripupTHlb,
                                       ripupTHub,
                                       max_reroute_iter,
                                       via_costs,
                                       scratches);
  }

  if (recovered_nets > 0) {
    logger_->warn(GRT,
                  183,
                  "Kept original routes for edges of {} nets because the 3D "
                  "maze router found no legal path.",
                  recovered_nets);
  }
}

void FastRouteCore::mazeRouteNet3D(const int netID,
                                   const int expand,
                                   const int ripupTHlb,
                                   const int ripupTHub,
                                   const int max_reroute_iter,
                                   const Maze3DViaCosts& via_costs,
                                   Maze3DScratch& scratch,
                                   bool& recovered_edge)
{
  const Edge3D* h_edges_base = h_edges_3D_.data();
  const Edge3D* v_edges_base = v_edges_3D_.data();
  const int x_grid = x_grid_;
  const int layer_stride = grid_hv_;
  std::vector<float>& wire_step_cost = scratch.wire_step_cost;

  FrNet* net = nets_[netID];
  int8_t edge_cost = 0;

  if (debug_->isOn() && debug_->tree3D && net->getDbNet() == debug_->net) {
    logger_->report("Tree 3D during maze route 3D");
    StTreeVisualization(sttrees_[netID], net, true);
  }

  const bool net_res_aware = enable_resistance_aware_ && net->isResAware();
  const std::vector<float>& down_via_cost
      = net_res_aware ? via_costs.down_res_aware : via_costs.down_default;
  const std::vector<float>& up_via_cost
      = net_res_aware ? via_costs.up_res_aware : via_costs.up_default;
  for (int l = 0; l < num_layers_; l++) {
    int wcost = 0;
    if (net_res_aware && via_costs.default_wire_res > 0.0) {
      const double cost = std::ceil(getWireResistance(l, tile_size_, net)
                                    / via_costs.default_wire_res);
      wcost = static_cast<int>(std::min<double>(cost, BIG_INT));
    }
    wire_step_cost[l] = 1.0f + wcost;
  }

  int enlarge = expand;
  const int num_terminals = sttrees_[netID].num_terminals;
  auto& treeedges = sttrees_[netID].edges;
  auto& treenodes = sttrees_[netID].nodes;
  const int origEng = enlarge;
  const int min_layer = net->getMinLayer();
  const int max_layer = net->getMaxLayer();

  // First pass processes all edges; subsequent passes retry only the edges
  // whose content was overwritten by a node shift (updateRouteType1/2).
  std::vector<int> edges_to_process(sttrees_[netID].num_edges());
  std::iota(edges_to_process.begin(), edges_to_process.end(), 0);
  int reroute_iter = 0;

  if (net->getDbNet() == debug_->net) {
    logger_->report("Edges: {}", edges_to_process.size());
  }

  while (!edges_to_process.empty()) {
    std::vector<int> next_retry;

    for (int edgeID : edges_to_process) {
      TreeEdge* treeedge = &treeedges[edgeID];

      if (treeedge->len >= ripupTHub || treeedge->len <= ripupTHlb) {
        continue;
      }

      int n1 = treeedge->n1;
      int n2 = treeedge->n2;
      const int n1x = treenodes[n1].x;
      const int n1y = treenodes[n1].y;
      const int n2x = treenodes[n2].x;
      const int n2y = treenodes[n2].y;

      const auto [ymin, ymax] = std::minmax(n1y, n2y);
      const auto [xmin, xmax] = std::minmax(n1x, n2x);

      int original_len = treeedge->len;

      // Debug mode edges 3D
      if (debug_->isOn() && debug_->edges3D && net->getDbNet() == debug_->net) {
        logger_->report(
            "Edge {} 3D during maze route 3D ({},{}) -> ({},{}) - M{}",
            edgeID,
            n1x * tile_size_,
            n1y * tile_size_,
            n2x * tile_size_,
            n2y * tile_size_,
            treeedge->route.grids.back().layer);
        StTreeVisualization(sttrees_[netID], net, true);
      }

      // ripup the routing for the edge
      if (!newRipup3DType3(netID, edgeID, scratch.pending_updates)) {
        continue;
      }

      enlarge = std::min(origEng, treeedge->route.routelen);

      const int regionX1 = std::max(0, xmin - enlarge);
      const int regionX2 = std::min(x_grid - 1, xmax + enlarge);
      const int regionY1 = std::max(0, ymin - enlarge);
      const int regionY2 = std::min(y_grid_ - 1, ymax + enlarge);
      if (scratch.check_guard_env
          && (regionX1 < scratch.guard_x1 || regionX2 > scratch.guard_x2
              || regionY1 < scratch.guard_y1 || regionY2 > scratch.guard_y2)) {
        scratch.envelope_escaped = true;
        return;
      }

      bool n1Shift = false;
      bool n2Shift = false;
      int n1a = treeedge->n1a;
      int n2a = treeedge->n2a;

      scratch.resetRegion(regionX1, regionX2, regionY1, regionY2);
      const int reg_w = scratch.region_width;
      const int reg_hv = scratch.region_area;
      Maze3DNode* const nodes = scratch.nodes.data();
      const uint16_t cur_stamp = scratch.cur_stamp;
      MinHeap3D& src_heap = scratch.src_heap;

      setupHeap3D(netID, edgeID, scratch);

      int ind1 = src_heap.topIdx();

      for (const int i : scratch.dest_heap) {
        nodes[i].is_dest = 1;
      }

      // Track searches that cannot reach the destination subtree.
      bool heap_underflow = false;

      while (!nodes[ind1].is_dest) {
        const Maze3DNode cur = nodes[ind1];
        src_heap.removeMin(nodes);

        const int curL = ind1 / reg_hv;
        const int remd = ind1 % reg_hv;
        const int curX = regionX1 + remd % reg_w;
        const int curY = regionY1 + remd / reg_w;
        const int g_idx = curL * layer_stride + curY * x_grid + curX;

        const int cur_d1 = cur.d1;
        const int cur_path_len = cur.path_len;
        const Direction cur_dir = cur.dir;

        edge_cost = net->getLayerEdgeCost(curL);

        if (min_layer <= curL && curL <= max_layer) {
          const int new_len = cur_path_len + 1;
          const float penalty
              = (new_len > original_len && net_res_aware) ? detour_penalty_ : 0;
          const float tmp = cur_d1 + wire_step_cost[curL] + penalty;
          const int tmp_int = static_cast<int>(tmp);

          const bool Horizontal
              = layer_directions_[curL] == odb::dbTechLayerDir::HORIZONTAL;

          if (Horizontal) {
            if (curX > regionX1 && cur_dir != Direction::East
                && h_edges_base[g_idx - 1].usage + edge_cost
                       <= h_edges_base[g_idx - 1].cap) {
              relaxNeighbor3D(ind1 - 1,
                              tmp,
                              tmp_int,
                              new_len,
                              Direction::West,
                              cur_stamp,
                              nodes,
                              src_heap);
            }
            if (curX < regionX2 && cur_dir != Direction::West
                && h_edges_base[g_idx].usage + edge_cost
                       <= h_edges_base[g_idx].cap) {
              relaxNeighbor3D(ind1 + 1,
                              tmp,
                              tmp_int,
                              new_len,
                              Direction::East,
                              cur_stamp,
                              nodes,
                              src_heap);
            }
          } else {
            if (curY > regionY1 && cur_dir != Direction::South
                && v_edges_base[g_idx - x_grid].usage + edge_cost
                       <= v_edges_base[g_idx - x_grid].cap) {
              relaxNeighbor3D(ind1 - reg_w,
                              tmp,
                              tmp_int,
                              new_len,
                              Direction::North,
                              cur_stamp,
                              nodes,
                              src_heap);
            }
            if (curY < regionY2 && cur_dir != Direction::North
                && v_edges_base[g_idx].usage + edge_cost
                       <= v_edges_base[g_idx].cap) {
              relaxNeighbor3D(ind1 + reg_w,
                              tmp,
                              tmp_int,
                              new_len,
                              Direction::South,
                              cur_stamp,
                              nodes,
                              src_heap);
            }
          }
        }

        if (curL > 0 && cur_dir != Direction::Up) {
          const float tmp = cur_d1 + down_via_cost[curL];
          relaxNeighbor3D(ind1 - reg_hv,
                          tmp,
                          static_cast<int>(tmp),
                          cur_path_len,
                          Direction::Down,
                          cur_stamp,
                          nodes,
                          src_heap);
        }

        if (curL < num_layers_ - 1 && cur_dir != Direction::Down) {
          const float tmp = cur_d1 + up_via_cost[curL];
          relaxNeighbor3D(ind1 + reg_hv,
                          tmp,
                          static_cast<int>(tmp),
                          cur_path_len,
                          Direction::Up,
                          cur_stamp,
                          nodes,
                          src_heap);
        }

        if (src_heap.empty()) {
          // Recover the original route below instead of aborting.
          heap_underflow = true;
          break;
        }
        ind1 = src_heap.topIdx();
      }  // while loop

      for (const int i : scratch.dest_heap) {
        nodes[i].is_dest = 0;
      }

      if (heap_underflow) {
        debugPrint(logger_,
                   GRT,
                   "maze_3d",
                   1,
                   "Net {}: no 3D maze path found for edge {}; "
                   "recovering original route.",
                   nets_[netID]->getName(),
                   edgeID);
        recoverEdge(netID, edgeID, scratch.pending_updates);
        recovered_edge = true;
        continue;
      }
      // get the new route for the edge and store it in gridsX[] and
      // gridsY[] temporarily

      const int16_t crossL = ind1 / reg_hv;
      const int remd_cross = ind1 % reg_hv;
      const int16_t crossX = regionX1 + remd_cross % reg_w;
      const int16_t crossY = regionY1 + remd_cross / reg_w;

      int cnt = 0;
      int16_t curX = crossX;
      int16_t curY = crossY;
      int16_t curL = crossL;

      if (nodes[ind1].d1 == 0) {
        recoverEdge(netID, edgeID, scratch.pending_updates);
        continue;
      }

      std::vector<GPoint3D> tmp_grids;

      // Parent step offsets indexed by Direction (North..Down).
      constexpr std::array<int8_t, 7> kStepX{0, -1, 0, 1, 0, 0, 0};
      constexpr std::array<int8_t, 7> kStepY{1, 0, -1, 0, 0, 0, 0};
      constexpr std::array<int8_t, 7> kStepL{0, 0, 0, 0, 0, -1, 1};
      static_assert(static_cast<int>(Direction::North) == 0
                    && static_cast<int>(Direction::Down) == 6);

      int trace_idx = ind1;
      while (nodes[trace_idx].d1 != 0) {
        const int d = static_cast<int>(nodes[trace_idx].dir);
        curX += kStepX[d];
        curY += kStepY[d];
        curL += kStepL[d];
        trace_idx += kStepL[d] * reg_hv + kStepY[d] * reg_w + kStepX[d];
        tmp_grids.push_back(GPoint3D{.x = curX, .y = curY, .layer = curL});
        cnt++;
      }

      std::vector<GPoint3D> grids(tmp_grids.rbegin(), tmp_grids.rend());

      // add the connection point (crossX, crossY)
      grids.push_back(GPoint3D{.x = crossX, .y = crossY, .layer = crossL});
      cnt++;

      const int cnt_n1n2 = cnt;

      const int E1x = grids[0].x;
      const int E1y = grids[0].y;
      const int E2x = grids.back().x;
      const int E2y = grids.back().y;

      int headRoom = 0;
      int origL = grids[0].layer;

      while (headRoom < grids.size() && grids[headRoom].x == E1x
             && grids[headRoom].y == E1y) {
        headRoom++;
      }
      if (headRoom > 0) {
        headRoom--;
      }

      int lastL = grids[headRoom].layer;

      // change the tree structure according to the new routing for the tree
      // edge find E1 and E2, and the endpoints of the edges they are on

      const int edge_n1n2 = edgeID;
      // (1) consider subtree1
      if (n1 < num_terminals && (E1x != n1x || E1y != n1y)) {
        // split neighbor edge and return id new node
        n1 = splitEdge(treeedges, treenodes, n2, n1, edgeID);
        // calculate TreeNode variables for new node
        setTreeNodesVariables(netID, scratch.coord_dedup_map);
      }
      if (n1 >= num_terminals && (E1x != n1x || E1y != n1y))
      // n1 is not a pin and E1!=n1, then make change to subtree1,
      // otherwise, no change to subtree1
      {
        n1Shift = true;
        const int corE1
            = scratch.corr_edge[scratch.localIndex(origL, E1y, E1x)];

        const int endpt1 = treeedges[corE1].n1;
        const int endpt2 = treeedges[corE1].n2;

        // find A1, A2 and edge_n1A1, edge_n1A2
        int edge_n1A1, edge_n1A2;
        int A1, A2;
        if (treenodes[n1].nbr[0] == n2) {
          A1 = treenodes[n1].nbr[1];
          A2 = treenodes[n1].nbr[2];
          edge_n1A1 = treenodes[n1].edge[1];
          edge_n1A2 = treenodes[n1].edge[2];
        } else if (treenodes[n1].nbr[1] == n2) {
          A1 = treenodes[n1].nbr[0];
          A2 = treenodes[n1].nbr[2];
          edge_n1A1 = treenodes[n1].edge[0];
          edge_n1A2 = treenodes[n1].edge[2];
        } else {
          A1 = treenodes[n1].nbr[0];
          A2 = treenodes[n1].nbr[1];
          edge_n1A1 = treenodes[n1].edge[0];
          edge_n1A2 = treenodes[n1].edge[1];
        }

        if (endpt1 == n1 || endpt2 == n1)  // E1 is on (n1, A1) or (n1, A2)
        {
          // if E1 is on (n1, A2), switch A1 and A2 so that E1 is always on
          // (n1, A1)
          if (endpt1 == A2 || endpt2 == A2) {
            std::swap(A1, A2);
            std::swap(edge_n1A1, edge_n1A2);
          }

          // update route for edge (n1, A1), (n1, A2)
          updateRouteType13D(netID,
                             treenodes,
                             n1,
                             A1,
                             A2,
                             E1x,
                             E1y,
                             treeedges,
                             edge_n1A1,
                             edge_n1A2);

          // Both edges had their grids overwritten; schedule for retry.
          next_retry.push_back(edge_n1A1);
          next_retry.push_back(edge_n1A2);

          // update position for n1

          // treenodes[n1].l = E1l;
          treenodes[n1].assigned = true;
        }  // if E1 is on (n1, A1) or (n1, A2)
        else  // E1 is not on (n1, A1) or (n1, A2), but on (C1, C2)
        {
          const int C1 = endpt1;
          const int C2 = endpt2;
          const int edge_C1C2 = corE1;

          // update route for edge (n1, C1), (n1, C2) and (A1, A2)
          updateRouteType23D(netID,
                             treenodes,
                             n1,
                             A1,
                             A2,
                             C1,
                             C2,
                             E1x,
                             E1y,
                             treeedges,
                             edge_n1A1,
                             edge_n1A2,
                             edge_C1C2);
          // All three edges had their grids overwritten; schedule for retry.
          next_retry.push_back(edge_n1A1);
          next_retry.push_back(edge_n1A2);
          next_retry.push_back(edge_C1C2);
          // update position for n1
          treenodes[n1].x = E1x;
          treenodes[n1].y = E1y;
          treenodes[n1].assigned = true;
          // update 3 edges (n1, A1)->(C1, n1), (n1, A2)->(n1, C2), (C1,
          // C2)->(A1, A2)
          const int edge_n1C1 = edge_n1A1;
          treeedges[edge_n1C1].n1 = C1;
          treeedges[edge_n1C1].n2 = n1;
          const int edge_n1C2 = edge_n1A2;
          treeedges[edge_n1C2].n1 = n1;
          treeedges[edge_n1C2].n2 = C2;
          const int edge_A1A2 = edge_C1C2;
          treeedges[edge_A1A2].n1 = A1;
          treeedges[edge_A1A2].n2 = A2;
          // update nbr and edge for 5 nodes n1, A1, A2, C1, C2
          // n1's nbr (n2, A1, A2)->(n2, C1, C2)
          treenodes[n1].nbr[0] = n2;
          treenodes[n1].edge[0] = edge_n1n2;
          treenodes[n1].nbr[1] = C1;
          treenodes[n1].edge[1] = edge_n1C1;
          treenodes[n1].nbr[2] = C2;
          treenodes[n1].edge[2] = edge_n1C2;
          // A1's nbr n1->A2
          for (int i = 0; i < 3; i++) {
            if (treenodes[A1].nbr[i] == n1) {
              treenodes[A1].nbr[i] = A2;
              treenodes[A1].edge[i] = edge_A1A2;
              break;
            }
          }
          // A2's nbr n1->A1
          for (int i = 0; i < 3; i++) {
            if (treenodes[A2].nbr[i] == n1) {
              treenodes[A2].nbr[i] = A1;
              treenodes[A2].edge[i] = edge_A1A2;
              break;
            }
          }
          // C1's nbr C2->n1
          for (int i = 0; i < 3; i++) {
            if (treenodes[C1].nbr[i] == C2) {
              treenodes[C1].nbr[i] = n1;
              treenodes[C1].edge[i] = edge_n1C1;
              break;
            }
          }
          // C2's nbr C1->n1
          for (int i = 0; i < 3; i++) {
            if (treenodes[C2].nbr[i] == C1) {
              treenodes[C2].nbr[i] = n1;
              treenodes[C2].edge[i] = edge_n1C2;
              break;
            }
          }
        }  // else E1 is not on (n1, A1) or (n1, A2), but on (C1, C2)
      }  // n1 is not a pin and E1!=n1
      else {
        newUpdateNodeLayers(treenodes, edge_n1n2, n1a, lastL);
      }

      origL = grids[cnt_n1n2 - 1].layer;
      int tailRoom = cnt_n1n2 - 1;

      while (tailRoom > 0 && grids[tailRoom].x == E2x
             && grids[tailRoom].y == E2y) {
        tailRoom--;
      }
      if (tailRoom < cnt_n1n2 - 1) {
        tailRoom++;
      }

      lastL = grids[tailRoom].layer;

      // (2) consider subtree2
      if (n2 < num_terminals && (E2x != n2x || E2y != n2y)) {
        // split neighbor edge and return id new node
        n2 = splitEdge(treeedges, treenodes, n1, n2, edgeID);
        // calculate TreeNode variables for new node
        setTreeNodesVariables(netID, scratch.coord_dedup_map);
      }
      if (n2 >= num_terminals && (E2x != n2x || E2y != n2y))
      // n2 is not a pin and E2!=n2, then make change to subtree2,
      // otherwise, no change to subtree2
      {
        // find the endpoints of the edge E1 is on

        n2Shift = true;
        const int corE2
            = scratch.corr_edge[scratch.localIndex(origL, E2y, E2x)];
        const int endpt1 = treeedges[corE2].n1;
        const int endpt2 = treeedges[corE2].n2;

        // find B1, B2
        int edge_n2B1, edge_n2B2;
        int B1, B2;
        if (treenodes[n2].nbr[0] == n1) {
          B1 = treenodes[n2].nbr[1];
          B2 = treenodes[n2].nbr[2];
          edge_n2B1 = treenodes[n2].edge[1];
          edge_n2B2 = treenodes[n2].edge[2];
        } else if (treenodes[n2].nbr[1] == n1) {
          B1 = treenodes[n2].nbr[0];
          B2 = treenodes[n2].nbr[2];
          edge_n2B1 = treenodes[n2].edge[0];
          edge_n2B2 = treenodes[n2].edge[2];
        } else {
          B1 = treenodes[n2].nbr[0];
          B2 = treenodes[n2].nbr[1];
          edge_n2B1 = treenodes[n2].edge[0];
          edge_n2B2 = treenodes[n2].edge[1];
        }

        if (endpt1 == n2 || endpt2 == n2)  // E2 is on (n2, B1) or (n2, B2)
        {
          // if E2 is on (n2, B2), switch B1 and B2 so that E2 is always on
          // (n2, B1)
          if (endpt1 == B2 || endpt2 == B2) {
            std::swap(B1, B2);
            std::swap(edge_n2B1, edge_n2B2);
          }

          // update route for edge (n2, B1), (n2, B2)
          updateRouteType13D(netID,
                             treenodes,
                             n2,
                             B1,
                             B2,
                             E2x,
                             E2y,
                             treeedges,
                             edge_n2B1,
                             edge_n2B2);

          // Both edges had their grids overwritten; schedule for retry.
          next_retry.push_back(edge_n2B1);
          next_retry.push_back(edge_n2B2);

          // update position for n2
          treenodes[n2].assigned = true;
        }  // if E2 is on (n2, B1) or (n2, B2)
        else  // E2 is not on (n2, B1) or (n2, B2), but on (d1_3D, d2_3D)
        {
          const int D1 = endpt1;
          const int D2 = endpt2;
          const int edge_D1D2 = corE2;

          // update route for edge (n2, d1_3D), (n2, d2_3D) and (B1, B2)
          updateRouteType23D(netID,
                             treenodes,
                             n2,
                             B1,
                             B2,
                             D1,
                             D2,
                             E2x,
                             E2y,
                             treeedges,
                             edge_n2B1,
                             edge_n2B2,
                             edge_D1D2);
          // All three edges had their grids overwritten; schedule for retry.
          next_retry.push_back(edge_n2B1);
          next_retry.push_back(edge_n2B2);
          next_retry.push_back(edge_D1D2);
          // update position for n2
          treenodes[n2].x = E2x;
          treenodes[n2].y = E2y;
          treenodes[n2].assigned = true;
          // update 3 edges (n2, B1)->(d1_3D, n2), (n2, B2)->(n2, d2_3D),
          // (d1_3D, d2_3D)->(B1, B2)
          const int edge_n2D1 = edge_n2B1;
          treeedges[edge_n2D1].n1 = D1;
          treeedges[edge_n2D1].n2 = n2;
          const int edge_n2D2 = edge_n2B2;
          treeedges[edge_n2D2].n1 = n2;
          treeedges[edge_n2D2].n2 = D2;
          const int edge_B1B2 = edge_D1D2;
          treeedges[edge_B1B2].n1 = B1;
          treeedges[edge_B1B2].n2 = B2;
          // update nbr and edge for 5 nodes n2, B1, B2, d1_3D, d2_3D
          // n1's nbr (n1, B1, B2)->(n1, d1_3D, d2_3D)
          treenodes[n2].nbr[0] = n1;
          treenodes[n2].edge[0] = edge_n1n2;
          treenodes[n2].nbr[1] = D1;
          treenodes[n2].edge[1] = edge_n2D1;
          treenodes[n2].nbr[2] = D2;
          treenodes[n2].edge[2] = edge_n2D2;
          // B1's nbr n2->B2
          for (int i = 0; i < 3; i++) {
            if (treenodes[B1].nbr[i] == n2) {
              treenodes[B1].nbr[i] = B2;
              treenodes[B1].edge[i] = edge_B1B2;
              break;
            }
          }
          // B2's nbr n2->B1
          for (int i = 0; i < 3; i++) {
            if (treenodes[B2].nbr[i] == n2) {
              treenodes[B2].nbr[i] = B1;
              treenodes[B2].edge[i] = edge_B1B2;
              break;
            }
          }
          // D1's nbr D2->n2
          for (int i = 0; i < 3; i++) {
            if (treenodes[D1].nbr[i] == D2) {
              treenodes[D1].nbr[i] = n2;
              treenodes[D1].edge[i] = edge_n2D1;
              break;
            }
          }
          // D2's nbr D1->n2
          for (int i = 0; i < 3; i++) {
            if (treenodes[D2].nbr[i] == D1) {
              treenodes[D2].nbr[i] = n2;
              treenodes[D2].edge[i] = edge_n2D2;
              break;
            }
          }
        }  // else E2 is not on (n2, B1) or (n2, B2), but on (d1_3D,
           // d2_3D)
      } else  // n2 is not a pin and E2!=n2
      {
        newUpdateNodeLayers(treenodes, edge_n1n2, n2a, lastL);
      }

      const int newcnt_n1n2 = tailRoom - headRoom + 1;

      // update route for edge (n1, n2) and edge usage
      if (treeedges[edge_n1n2].route.type == RouteType::MazeRoute) {
        treeedges[edge_n1n2].route.grids.clear();
      }

      // avoid resizing vector with negative value.
      // this may happen when all elements of gridsX and gridsY are the
      // same.
      if (newcnt_n1n2 > 0) {
        treeedges[edge_n1n2].route.grids.resize(newcnt_n1n2);
      }
      treeedges[edge_n1n2].route.type = RouteType::MazeRoute;
      treeedges[edge_n1n2].route.routelen = newcnt_n1n2 - 1;
      treeedges[edge_n1n2].len = abs(E1x - E2x) + abs(E1y - E2y);

      int j = headRoom;
      for (int i = 0; i < newcnt_n1n2; i++) {
        treeedges[edge_n1n2].route.grids[i] = grids[j];
        j++;
      }

      // update edge usage
      for (int i = headRoom; i < tailRoom; i++) {
        if (grids[i].layer == grids[i + 1].layer) {
          if (grids[i].x == grids[i + 1].x)  // a vertical edge
          {
            const int min_y = std::min(grids[i].y, grids[i + 1].y);
            applyUsageUpdate(grids[i].x,
                             min_y,
                             grids[i].layer,
                             EdgeDirection::Vertical,
                             net,
                             1,
                             scratch.pending_updates);
          } else  // a horizontal edge
          {
            const int min_x = std::min(grids[i].x, grids[i + 1].x);
            applyUsageUpdate(min_x,
                             grids[i].y,
                             grids[i].layer,
                             EdgeDirection::Horizontal,
                             net,
                             1,
                             scratch.pending_updates);
          }
        }
      }

      if (!n1Shift && !n2Shift) {
        continue;
      }
      setTreeNodesVariables(netID, scratch.coord_dedup_map);
    }  // edges loop

    // Deduplicate the retry set.
    std::ranges::sort(next_retry);
    next_retry.erase(std::ranges::unique(next_retry).begin(), next_retry.end());

    // Stop if nothing shifted, or the iteration cap is reached.
    if (next_retry.empty() || reroute_iter >= max_reroute_iter) {
      break;
    }
    edges_to_process = std::move(next_retry);
    reroute_iter++;
  }  // while edges_to_process
}

}  // namespace grt
