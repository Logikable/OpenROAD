// SPDX-License-Identifier: BSD-3-Clause
// Copyright (c) 2026-2026, The OpenROAD Authors

#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <set>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

#include "FastRoute.h"
#include "grt/GRoute.h"
#include "gtest/gtest.h"
#include "odb/db.h"
#include "odb/dbTypes.h"
#include "sta/MinMax.hh"
#include "stt/SteinerTreeBuilder.h"
#include "tst/fixture.h"
#include "utl/ServiceRegistry.h"

namespace grt {

class Maze3DTestPeer
{
 public:
  static int lastMaze3DRollbacks(const FastRouteCore& router)
  {
    return router.last_maze3d_rollbacks_;
  }

  static Maze3DNetEnvelope computeEnvelope(const FastRouteCore& router,
                                           int net_id,
                                           int expand,
                                           int ripup_lb,
                                           int ripup_ub)
  {
    return router.computeMaze3DNetEnvelope(
        router.sttrees_[net_id], expand, ripup_lb, ripup_ub);
  }

  static bool routeNetWithGuardAndRollback(FastRouteCore& router,
                                           int net_id,
                                           int expand,
                                           int ripup_lb,
                                           int ripup_ub,
                                           const Maze3DNetEnvelope& guard)
  {
    const Maze3DViaCosts via_costs = router.computeMaze3DViaCosts();
    Maze3DScratch scratch;
    scratch.num_layers = router.num_layers_;
    scratch.big_int = router.BIG_INT;
    scratch.wire_step_cost.resize(router.num_layers_);
    std::vector<PendingGraphUpdate> updates;
    scratch.pending_updates = &updates;
    scratch.check_guard_env = true;
    scratch.envelope_escaped = false;
    scratch.guard_x1 = guard.x1;
    scratch.guard_x2 = guard.x2;
    scratch.guard_y1 = guard.y1;
    scratch.guard_y2 = guard.y2;
    const StTree saved_tree = router.sttrees_[net_id];
    bool recovered = false;
    router.mazeRouteNet3D(net_id,
                          expand,
                          ripup_lb,
                          ripup_ub,
                          /*max_reroute_iter=*/0,
                          via_costs,
                          scratch,
                          recovered);
    if (scratch.envelope_escaped) {
      router.rollbackMaze3DUpdates(updates);
      router.sttrees_[net_id] = saved_tree;
    }
    return scratch.envelope_escaped;
  }

  static Maze3DDag buildDag(const FastRouteCore& router,
                            const std::vector<int>& active,
                            int expand,
                            int ripup_lb,
                            int ripup_ub)
  {
    return router.buildMaze3DDag(
        active, 0, static_cast<int>(active.size()), expand, ripup_lb, ripup_ub);
  }

  static void setViaCost(FastRouteCore& router, int cost)
  {
    router.via_cost_ = cost;
  }

  static void setTree(FastRouteCore& router, int net_id, StTree tree)
  {
    router.sttrees_[net_id] = std::move(tree);
  }

  static StTree getTree(const FastRouteCore& router, int net_id)
  {
    return router.sttrees_[net_id];
  }

  static void initializeResistanceAware(FastRouteCore& router)
  {
    router.preProcessTechLayers();
  }

  static FrNet* getNet(const FastRouteCore& router, int net_id)
  {
    return router.nets_[net_id];
  }

  static void routeResistanceAware(FastRouteCore& router)
  {
    router.mazeRouteMSMDOrder3D(
        /*expand=*/3, /*ripupTHlb=*/0, /*ripupTHub=*/10);
  }

  static void route(FastRouteCore& router,
                    const std::vector<int>& net_ids,
                    int expand = 3,
                    int ripup_ub = 10)
  {
    router.getOverflow3D();
    router.tree_order_pv_.clear();
    for (int net_id : net_ids) {
      OrderNetPin order{};
      order.treeIndex = net_id;
      router.tree_order_pv_.push_back(order);
    }
    router.mazeRouteMSMDOrder3D(expand, /*ripupTHlb=*/0, ripup_ub);
    router.getOverflow3D();
  }

  static std::vector<int> getUsage(const FastRouteCore& router)
  {
    std::vector<int> result;
    for (int y = 0; y < router.y_grid_; y++) {
      for (int x = 0; x < router.x_grid_ - 1; x++) {
        result.push_back(router.graph2d_.getUsageH(x, y));
        for (int layer = 0; layer < router.num_layers_; layer++) {
          result.push_back(router.h_edges_3D_[layer][y][x].usage);
        }
      }
    }
    for (int y = 0; y < router.y_grid_ - 1; y++) {
      for (int x = 0; x < router.x_grid_; x++) {
        result.push_back(router.graph2d_.getUsageV(x, y));
        for (int layer = 0; layer < router.num_layers_; layer++) {
          result.push_back(router.v_edges_3D_[layer][y][x].usage);
        }
      }
    }
    return result;
  }

  struct SearchState
  {
    bool source_empty;
    bool destination_marks_clear;
    bool region_clear;
  };

  static SearchState getSearchState(const FastRouteCore& router)
  {
    const auto marked = [](bool value) { return value; };
    return {router.maze_3d_scratch_.src_heap.empty(),
            !std::any_of(router.maze_3d_scratch_.pop_heap2.begin(),
                         router.maze_3d_scratch_.pop_heap2.end(),
                         marked),
            !std::any_of(
                router.in_region_.data(),
                router.in_region_.data() + router.in_region_.num_elements(),
                marked)};
  }
};

namespace {

struct RoutedEdge
{
  int n1;
  int n2;
  std::vector<GPoint3D> grids;
};

// Exercise the 3D search directly with synthetic routed trees.
class Maze3DTest : public tst::Fixture
{
 protected:
  static constexpr int kXGrid = 3;
  static constexpr int kYGrid = 4;
  static constexpr int kNumLayers = 2;

  void SetUp() override
  {
    logger_.setDebugLevel(utl::GRT, "overflowcheck", 1);
    tech_ = odb::dbTech::create(db_.get(), "tech");
    auto* chip = odb::dbChip::create(db_.get(), tech_);
    block_ = odb::dbBlock::create(chip, "top");
    router_ = std::make_unique<FastRouteCore>(
        db_.get(), &logger_, &registry_, &stt_builder_, getSta());
    router_->setTileSize(100);
    router_->setGridsAndLayers(kXGrid, kYGrid, kNumLayers);
    router_->addLayerDirection(0, odb::dbTechLayerDir::HORIZONTAL);
    router_->addLayerDirection(1, odb::dbTechLayerDir::VERTICAL);
    router_->initEdges();
    router_->initAuxVar();
    router_->setIncrementalGrt(true);
    Maze3DTestPeer::setViaCost(*router_, 1);
    for (int y = 0; y < kYGrid; y++) {
      for (int x = 0; x < kXGrid - 1; x++) {
        router_->setEdgeCapacity(x, y, x + 1, y, 1, 10);
      }
    }
    for (int y = 0; y < kYGrid - 1; y++) {
      for (int x = 0; x < kXGrid; x++) {
        router_->setEdgeCapacity(x, y, x, y + 1, 2, 10);
      }
    }
    skipped_net_ = addNet("skipped", {});
  }

  int addNet(const char* name,
             const std::vector<GPoint3D>& grids,
             bool is_clock = false)
  {
    if (grids.empty()) {
      return addTreeNet(name, {}, {}, {}, is_clock);
    }
    return addTreeNet(
        name, {grids.front(), grids.back()}, {}, {{0, 1, grids}}, is_clock);
  }

  int addTreeNet(const char* name,
                 const std::vector<GPoint3D>& pins,
                 const std::vector<GPoint3D>& steiner_points,
                 const std::vector<RoutedEdge>& edges,
                 bool is_clock = false)
  {
    auto* db_net = odb::dbNet::create(block_, name);
    FrNet* net = router_->addNet(db_net,
                                 is_clock,
                                 /*is_local=*/pins.empty(),
                                 /*driver_idx=*/0,
                                 /*cost=*/1,
                                 /*min_layer=*/0,
                                 /*max_layer=*/kNumLayers - 1,
                                 /*slack=*/0,
                                 /*edge_cost_per_layer=*/nullptr);
    int net_id;
    bool exists;
    router_->getNetId(db_net, net_id, exists);
    EXPECT_TRUE(exists);
    for (const auto& pin : pins) {
      net->addPin(pin.x, pin.y, pin.layer);
    }

    StTree tree;
    tree.num_terminals = pins.size();
    std::vector<GPoint3D> points = pins;
    points.insert(points.end(), steiner_points.begin(), steiner_points.end());
    const int num_points = static_cast<int>(points.size());
    for (int i = 0; i < num_points; i++) {
      const auto& point = points[i];
      if (i < tree.num_terminals) {
        tree.node_to_pin_idx[i] = i;
      }
      TreeNode node{};
      node.x = point.x;
      node.y = point.y;
      node.stackAlias = i;
      node.assigned = true;
      std::ranges::fill(node.nbr, -1);
      std::ranges::fill(node.edge, -1);
      node.botL = node.topL = point.layer;
      tree.nodes.push_back(node);
    }
    for (const auto& routed_edge : edges) {
      const auto& grids = routed_edge.grids;
      const int edge_id = tree.edges.size();
      TreeEdge edge;
      edge.n1 = edge.n1a = routed_edge.n1;
      edge.n2 = edge.n2a = routed_edge.n2;
      edge.assigned = true;
      edge.len = std::abs(grids.front().x - grids.back().x)
                 + std::abs(grids.front().y - grids.back().y);
      edge.route.type = RouteType::MazeRoute;
      edge.route.grids = grids;
      edge.route.routelen = grids.size() - 1;
      for (int node_id : {edge.n1, edge.n2}) {
        auto& node = tree.nodes[node_id];
        const int layer
            = node_id == edge.n1 ? grids.front().layer : grids.back().layer;
        node.nbr[node.nbr_count] = node_id == edge.n1 ? edge.n2 : edge.n1;
        node.edge[node.nbr_count++] = edge_id;
        node.eID[node.conCNT] = edge_id;
        node.heights[node.conCNT++] = layer;
        node.botL = std::min<int>(node.botL, layer);
        node.topL = std::max<int>(node.topL, layer);
      }
      for (int i = 0; i < edge.route.routelen; i++) {
        const auto& from = grids[i];
        const auto& to = grids[i + 1];
        if (from.layer == to.layer) {
          router_->updateEdge2DAnd3DUsage(std::min(from.x, to.x),
                                          std::min(from.y, to.y),
                                          std::max(from.x, to.x),
                                          std::max(from.y, to.y),
                                          from.layer + 1,
                                          1,
                                          db_net);
        }
      }
      tree.edges.push_back(std::move(edge));
    }
    Maze3DTestPeer::setTree(*router_, net_id, std::move(tree));
    return net_id;
  }

  int addBlockedNet(const char* name = "blocked")
  {
    const int net_id = addNet(name,
                              {{0, 0, 0},
                               {1, 0, 0},
                               {1, 0, 1},
                               {1, 1, 1},
                               {1, 2, 1},
                               {1, 2, 0},
                               {2, 2, 0}});
    // Block both planar exits while allowing layer changes at the source.
    router_->addAdjustment(0, 0, 1, 0, 1, 0, true);
    router_->addAdjustment(0, 0, 0, 1, 2, 0, true);
    return net_id;
  }

  void route(const std::vector<int>& net_ids)
  {
    // The non-resistance-aware pass processes only the first 90% of nets.
    auto order = net_ids;
    order.push_back(skipped_net_);
    Maze3DTestPeer::route(*router_, order);
  }

  StTree tree(int net_id) const
  {
    return Maze3DTestPeer::getTree(*router_, net_id);
  }

  std::vector<int> usage() const { return Maze3DTestPeer::getUsage(*router_); }

  void expectRoute(int net_id,
                   const std::vector<GPoint3D>& expected,
                   int edge_id = 0) const
  {
    const auto actual = tree(net_id);
    const auto& edge = actual.edges[edge_id];
    EXPECT_EQ(edge.route.type, RouteType::MazeRoute);
    EXPECT_EQ(edge.route.routelen, expected.size() - 1);
    ASSERT_EQ(edge.route.grids.size(), expected.size());
    for (std::size_t i = 0; i < expected.size(); i++) {
      SCOPED_TRACE(i);
      EXPECT_EQ(edge.route.grids[i].x, expected[i].x);
      EXPECT_EQ(edge.route.grids[i].y, expected[i].y);
      EXPECT_EQ(edge.route.grids[i].layer, expected[i].layer);
    }
  }

  void expectNodeConnections(int net_id, const StTree& expected) const
  {
    const auto actual = tree(net_id);
    ASSERT_EQ(actual.nodes.size(), expected.nodes.size());
    for (std::size_t i = 0; i < actual.nodes.size(); i++) {
      SCOPED_TRACE(i);
      const auto& node = actual.nodes[i];
      const auto& original = expected.nodes[i];
      EXPECT_TRUE(node.assigned);
      EXPECT_EQ(node.x, original.x);
      EXPECT_EQ(node.y, original.y);
      EXPECT_EQ(node.stackAlias, original.stackAlias);
      EXPECT_EQ(node.nbr_count, original.nbr_count);
      ASSERT_EQ(node.conCNT, original.conCNT);
      EXPECT_EQ(node.botL, original.botL);
      EXPECT_EQ(node.topL, original.topL);
      for (int j = 0; j < 3; j++) {
        EXPECT_EQ(node.nbr[j], original.nbr[j]);
        EXPECT_EQ(node.edge[j], original.edge[j]);
      }
      std::vector<std::pair<int, int>> connections;
      std::vector<std::pair<int, int>> original_connections;
      for (int j = 0; j < node.conCNT; j++) {
        connections.emplace_back(node.eID[j], node.heights[j]);
      }
      for (int j = 0; j < original.conCNT; j++) {
        original_connections.emplace_back(original.eID[j], original.heights[j]);
      }
      std::ranges::sort(connections);
      std::ranges::sort(original_connections);
      EXPECT_EQ(connections, original_connections);
    }
  }

  void expectSearchExhausted() const
  {
    const auto state = Maze3DTestPeer::getSearchState(*router_);
    EXPECT_TRUE(state.source_empty);
    EXPECT_TRUE(state.destination_marks_clear);
    EXPECT_TRUE(state.region_clear);
  }

  void enableResistanceAware()
  {
    auto* m1
        = odb::dbTechLayer::create(tech_, "M1", odb::dbTechLayerType::ROUTING);
    m1->setDirection(odb::dbTechLayerDir::HORIZONTAL);
    m1->setWidth(100);
    m1->setResistance(10.0);
    auto* v1 = odb::dbTechLayer::create(tech_, "V1", odb::dbTechLayerType::CUT);
    v1->setResistance(10.0);
    auto* m2
        = odb::dbTechLayer::create(tech_, "M2", odb::dbTechLayerType::ROUTING);
    m2->setDirection(odb::dbTechLayerDir::VERTICAL);
    m2->setWidth(100);
    m2->setResistance(10.0);
    Maze3DTestPeer::initializeResistanceAware(*router_);
    router_->setResistanceAware(true);
  }

  int addDetourNet(const char* name, float slack, bool is_clock = false)
  {
    const int net_id = addNet(name,
                              {{0, 2, 0},
                               {0, 2, 1},
                               {0, 1, 1},
                               {0, 1, 0},
                               {1, 1, 0},
                               {2, 1, 0},
                               {2, 1, 1},
                               {2, 2, 1},
                               {2, 2, 0}},
                              is_clock);
    FrNet* net = Maze3DTestPeer::getNet(*router_, net_id);
    net->setSlack(slack);
    return net_id;
  }

  odb::dbTech* tech_ = nullptr;
  odb::dbBlock* block_ = nullptr;
  utl::ServiceRegistry registry_{&logger_};
  stt::SteinerTreeBuilder stt_builder_{&logger_};
  std::unique_ptr<FastRouteCore> router_;
  int skipped_net_ = -1;
};

TEST_F(Maze3DTest, RestoresRouteAndUsageAfterHeapUnderflow)
{
  const int blocked_net = addBlockedNet();
  const auto original_tree = tree(blocked_net);
  const auto original_usage = usage();

  // Retry to detect usage leaks and duplicate node connections.
  for (int attempt = 0; attempt < 2; attempt++) {
    SCOPED_TRACE(attempt);
    ASSERT_NO_THROW(route({blocked_net}));
    expectSearchExhausted();
    expectRoute(blocked_net, original_tree.edges[0].route.grids);
    expectNodeConnections(blocked_net, original_tree);
    EXPECT_EQ(usage(), original_usage);
    EXPECT_EQ(logger_.getWarningCount(), attempt + 1);
  }
}

TEST_F(Maze3DTest, ContinuesRoutingAfterHeapUnderflow)
{
  const int blocked_net = addBlockedNet();
  const auto blocked_tree = tree(blocked_net);
  const int next_net = addNet("next",
                              {{0, 2, 0},
                               {0, 2, 1},
                               {0, 1, 1},
                               {0, 1, 0},
                               {1, 1, 0},
                               {2, 1, 0},
                               {2, 1, 1},
                               {2, 2, 1},
                               {2, 2, 0}});
  const auto next_tree = tree(next_net);

  ASSERT_NO_THROW(route({blocked_net, next_net}));

  expectRoute(blocked_net, blocked_tree.edges[0].route.grids);
  expectNodeConnections(blocked_net, blocked_tree);
  expectRoute(next_net, {{0, 2, 0}, {1, 2, 0}, {2, 2, 0}});
  expectNodeConnections(next_net, next_tree);
}

TEST_F(Maze3DTest, WarnsOnceWithRecoveredNetCount)
{
  const int first_net = addBlockedNet("first");
  const int second_net = addBlockedNet("second");

  logger_.redirectStringBegin();
  EXPECT_NO_THROW(route({first_net, second_net}));
  const std::string output = logger_.redirectStringEnd();

  EXPECT_EQ(logger_.getWarningCount(), 1);
  EXPECT_NE(output.find("[WARNING GRT-0183]"), std::string::npos);
  EXPECT_NE(output.find("edges of 2 nets"), std::string::npos);
}

TEST_F(Maze3DTest, DoesNotWarnWhenNoRecoveryIsNeeded)
{
  const std::vector<GPoint3D> grids{{0, 0, 0}, {1, 0, 0}, {2, 0, 0}};
  const int net = addNet("routable", grids);
  const auto original_tree = tree(net);

  ASSERT_NO_THROW(route({net}));

  expectRoute(net, grids);
  expectNodeConnections(net, original_tree);
  EXPECT_EQ(logger_.getWarningCount(), 0);
}

TEST_F(Maze3DTest, RestoresUpperLayerPinConnectionsAfterHeapUnderflow)
{
  const std::vector<GPoint3D> grids{{0, 0, 1}, {0, 1, 1}, {0, 2, 1}};
  const int net = addNet("upper_layer", grids);
  const auto original_tree = tree(net);
  const auto original_usage = usage();
  router_->addAdjustment(0, 0, 1, 0, 1, 0, true);
  router_->addAdjustment(0, 0, 0, 1, 2, 0, true);

  ASSERT_NO_THROW(route({net}));

  expectSearchExhausted();
  expectRoute(net, grids);
  expectNodeConnections(net, original_tree);
  EXPECT_EQ(usage(), original_usage);
  EXPECT_EQ(logger_.getWarningCount(), 1);
}

TEST_F(Maze3DTest, RecoversMultipleEdgesOfOneMultiPinNet)
{
  const int net = addTreeNet(
      "three_pin",
      {{0, 1, 1}, {2, 0, 1}, {2, 3, 1}},
      {{1, 2, 0}},
      {{0, 3, {{0, 1, 1}, {0, 2, 1}, {0, 2, 0}, {1, 2, 0}}},
       {3, 1, {{1, 2, 0}, {2, 2, 0}, {2, 2, 1}, {2, 1, 1}, {2, 0, 1}}},
       {3,
        2,
        {{1, 2, 0}, {1, 2, 1}, {1, 3, 1}, {1, 3, 0}, {2, 3, 0}, {2, 3, 1}}}});
  const auto original_tree = tree(net);
  const auto original_usage = usage();
  for (int y = 0; y < kYGrid; y++) {
    for (int x = 0; x < kXGrid - 1; x++) {
      router_->addAdjustment(x, y, x + 1, y, 1, 0, true);
    }
  }
  for (int y = 0; y < kYGrid - 1; y++) {
    for (int x = 0; x < kXGrid; x++) {
      router_->addAdjustment(x, y, x, y + 1, 2, 0, true);
    }
  }

  logger_.setDebugLevel(utl::GRT, "maze_3d", 1);
  logger_.redirectStringBegin();
  EXPECT_NO_THROW(route({net}));
  const std::string output = logger_.redirectStringEnd();

  expectSearchExhausted();
  const int num_edges = static_cast<int>(original_tree.edges.size());
  for (int edge_id = 0; edge_id < num_edges; edge_id++) {
    SCOPED_TRACE(edge_id);
    expectRoute(net, original_tree.edges[edge_id].route.grids, edge_id);
    const std::string diagnostic
        = "no 3D maze path found for edge " + std::to_string(edge_id) + ";";
    EXPECT_NE(output.find(diagnostic), std::string::npos);
  }
  expectNodeConnections(net, original_tree);
  EXPECT_EQ(usage(), original_usage);
  EXPECT_EQ(logger_.getWarningCount(), 1);
  EXPECT_NE(output.find("[WARNING GRT-0183]"), std::string::npos);
  EXPECT_NE(output.find("edges of 1 nets"), std::string::npos);
}

using Via = std::tuple<int, int, int, int>;

// Lists the vias of a route by position and layer pair, whichever way each
// via points. A via listed twice is a parallel resistor in the parasitics.
std::multiset<Via> getVias(const GRoute& route)
{
  std::multiset<Via> vias;
  for (const GSegment& segment : route) {
    if (segment.isVia() && segment.init_layer != segment.final_layer) {
      vias.emplace(segment.init_x,
                   segment.init_y,
                   std::min(segment.init_layer, segment.final_layer),
                   std::max(segment.init_layer, segment.final_layer));
    }
  }
  return vias;
}

TEST_F(Maze3DTest, Get3DRouteAddsSinkPinViaOnce)
{
  // The sink pin is below the edge, so its via stack is walked down to the
  // pin and back up.
  addTreeNet("sink_below_edge",
             {{1, 0, 0}, {1, 2, 0}},
             {},
             {{0, 1, {{1, 0, 1}, {1, 1, 1}, {1, 2, 1}}}});

  GRoute route;
  router_->get3DRoute(block_->findNet("sink_below_edge"), route);

  const std::multiset<Via> expected{{150, 50, 1, 2}, {150, 250, 1, 2}};
  EXPECT_EQ(getVias(route), expected);
  EXPECT_EQ(route.size(), 4);
}

TEST_F(Maze3DTest, Get3DRouteAddsColocatedPinViaOnce)
{
  // Two sink pins share a gcell on different layers. The routed edge climbs
  // to the upper pin, and the zero-length edge between the pins walks the
  // same via back down.
  addTreeNet("colocated_sinks",
             {{0, 1, 0}, {2, 1, 1}, {2, 1, 0}},
             {},
             {{0, 1, {{0, 1, 0}, {1, 1, 0}, {2, 1, 0}}},
              {1, 2, {{2, 1, 1}, {2, 1, 0}}}});

  GRoute route;
  router_->get3DRoute(block_->findNet("colocated_sinks"), route);

  const std::multiset<Via> expected{{250, 150, 1, 2}};
  EXPECT_EQ(getVias(route), expected);
  EXPECT_EQ(route.size(), 3);
}

TEST_F(Maze3DTest, PlanarRouteAddsCrossingViaOnce)
{
  // The edges cross at (1, 1) with opposite turns: the first turns from the
  // vertical to the horizontal layer, the second arrives horizontally and is
  // bridged up before it turns.
  addTreeNet("crossing_edges",
             {{1, 0, 1}, {2, 1, 0}, {0, 1, 0}, {1, 2, 1}},
             {},
             {{0, 1, {{1, 0, 1}, {1, 1, 1}, {2, 1, 0}}},
              {2, 3, {{0, 1, 0}, {1, 1, 0}, {1, 2, 1}}}});

  GRoute route;
  router_->getPlanarRoute(block_->findNet("crossing_edges"), route);

  const std::multiset<Via> expected{{150, 150, 1, 2}};
  EXPECT_EQ(getVias(route), expected);
  EXPECT_EQ(route.size(), 5);
}

TEST_F(Maze3DTest, IncrementalResistanceAwareSkipsOnlyUnconstrainedNonClockNets)
{
  enableResistanceAware();
  const int uncon_net = addDetourNet("unconstrained", sta::INF);
  const int clock_net
      = addDetourNet("unconstrained_clock", sta::INF, /*is_clock=*/true);
  const int pos_net = addDetourNet("pos_slack", 1.0f);
  const int zero_net = addDetourNet("zero_slack", 0.0f);
  const int neg_net = addDetourNet("neg_slack", -1.0f);
  const auto uncon_tree = tree(uncon_net);

  ASSERT_NO_THROW(Maze3DTestPeer::routeResistanceAware(*router_));

  const std::vector<GPoint3D> direct{{0, 2, 0}, {1, 2, 0}, {2, 2, 0}};
  expectRoute(uncon_net, uncon_tree.edges[0].route.grids);
  expectRoute(clock_net, direct);
  expectRoute(pos_net, direct);
  expectRoute(zero_net, direct);
  expectRoute(neg_net, direct);
  EXPECT_EQ(router_->totalOverflow(), 0);
}

TEST_F(Maze3DTest, InitialResistanceAwareSkipsNonNegativeSlackAndUnconstrained)
{
  router_->setIncrementalGrt(false);
  enableResistanceAware();
  const int uncon_net = addDetourNet("unconstrained", sta::INF);
  const int pos_net = addDetourNet("pos_slack", 1.0f);
  const int zero_net = addDetourNet("zero_slack", 0.0f);
  const int neg_net = addDetourNet("neg_slack", -1.0f);
  const auto uncon_tree = tree(uncon_net);
  const auto pos_tree = tree(pos_net);
  const auto zero_tree = tree(zero_net);

  ASSERT_NO_THROW(Maze3DTestPeer::routeResistanceAware(*router_));

  const std::vector<GPoint3D> direct{{0, 2, 0}, {1, 2, 0}, {2, 2, 0}};
  expectRoute(uncon_net, uncon_tree.edges[0].route.grids);
  expectRoute(pos_net, pos_tree.edges[0].route.grids);
  expectRoute(zero_net, zero_tree.edges[0].route.grids);
  expectRoute(neg_net, direct);
  EXPECT_EQ(router_->totalOverflow(), 0);
}

TEST_F(Maze3DTest, NonResistanceAwareRoutesUnconstrainedNets)
{
  const int uncon_net = addDetourNet("unconstrained", sta::INF);

  ASSERT_NO_THROW(route({uncon_net}));

  const std::vector<GPoint3D> direct{{0, 2, 0}, {1, 2, 0}, {2, 2, 0}};
  expectRoute(uncon_net, direct);
  EXPECT_EQ(router_->totalOverflow(), 0);
}

TEST_F(Maze3DTest, LargeRegionDecodeExceedsInt16)
{
  // Exercise a local routing region whose 2D area exceeds INT16_MAX (32,767),
  // verifying cross-point decoding (ind1 % reg_hv) does not truncate in 16-bit.
  constexpr int kBigX = 200;
  constexpr int kBigY = 200;
  constexpr int kBigLayers = 2;

  auto* big_block = odb::dbBlock::create(block_, "large_region");
  FastRouteCore big_router(
      db_.get(), &logger_, &registry_, &stt_builder_, getSta());
  big_router.setTileSize(100);
  big_router.setGridsAndLayers(kBigX, kBigY, kBigLayers);
  big_router.addLayerDirection(0, odb::dbTechLayerDir::HORIZONTAL);
  big_router.addLayerDirection(1, odb::dbTechLayerDir::VERTICAL);
  big_router.initEdges();
  big_router.initAuxVar();
  big_router.setIncrementalGrt(true);
  Maze3DTestPeer::setViaCost(big_router, 1);
  for (int y = 0; y < kBigY; y++) {
    for (int x = 0; x < kBigX - 1; x++) {
      big_router.setEdgeCapacity(x, y, x + 1, y, 1, 10);
    }
  }
  for (int y = 0; y < kBigY - 1; y++) {
    for (int x = 0; x < kBigX; x++) {
      big_router.setEdgeCapacity(x, y, x, y + 1, 2, 10);
    }
  }

  auto make_l_path = [](int x1, int y1, int x2, int y2) {
    std::vector<GPoint3D> pts;
    for (int x = x1; x <= x2; x++) {
      pts.push_back(GPoint3D{.x = static_cast<int16_t>(x),
                             .y = static_cast<int16_t>(y1),
                             .layer = 0});
    }
    for (int y = y1; y <= y2; y++) {
      pts.push_back(GPoint3D{.x = static_cast<int16_t>(x2),
                             .y = static_cast<int16_t>(y),
                             .layer = 1});
    }
    pts.push_back(GPoint3D{.x = static_cast<int16_t>(x2),
                           .y = static_cast<int16_t>(y2),
                           .layer = 0});
    return pts;
  };

  auto add_big_net = [&](const char* name,
                         const std::vector<GPoint3D>& pins,
                         const std::vector<RoutedEdge>& edges) {
    auto* db_net = odb::dbNet::create(big_block, name);
    FrNet* net = big_router.addNet(db_net,
                                   /*is_clock=*/false,
                                   /*is_local=*/false,
                                   /*driver_idx=*/0,
                                   /*cost=*/1,
                                   /*min_layer=*/0,
                                   /*max_layer=*/kBigLayers - 1,
                                   /*slack=*/0,
                                   /*edge_cost_per_layer=*/nullptr);
    int net_id = -1;
    bool exists = false;
    big_router.getNetId(db_net, net_id, exists);
    EXPECT_TRUE(exists);
    for (const auto& pin : pins) {
      net->addPin(pin.x, pin.y, pin.layer);
    }
    StTree tree;
    tree.num_terminals = static_cast<int>(pins.size());
    for (int i = 0; i < tree.num_terminals; i++) {
      tree.node_to_pin_idx[i] = i;
      TreeNode node{};
      node.x = pins[i].x;
      node.y = pins[i].y;
      node.stackAlias = i;
      node.assigned = true;
      std::ranges::fill(node.nbr, -1);
      std::ranges::fill(node.edge, -1);
      node.botL = node.topL = pins[i].layer;
      tree.nodes.push_back(node);
    }
    for (const auto& routed_edge : edges) {
      const auto& grids = routed_edge.grids;
      const int edge_id = static_cast<int>(tree.edges.size());
      TreeEdge edge;
      edge.n1 = edge.n1a = routed_edge.n1;
      edge.n2 = edge.n2a = routed_edge.n2;
      edge.assigned = true;
      edge.len = std::abs(grids.front().x - grids.back().x)
                 + std::abs(grids.front().y - grids.back().y);
      edge.route.type = RouteType::MazeRoute;
      edge.route.grids = grids;
      edge.route.routelen = static_cast<int>(grids.size()) - 1;
      for (int node_id : {edge.n1, edge.n2}) {
        auto& node = tree.nodes[node_id];
        const int layer
            = node_id == edge.n1 ? grids.front().layer : grids.back().layer;
        node.nbr[node.nbr_count] = node_id == edge.n1 ? edge.n2 : edge.n1;
        node.edge[node.nbr_count++] = edge_id;
        node.eID[node.conCNT] = edge_id;
        node.heights[node.conCNT++] = layer;
        node.botL = std::min<int>(node.botL, layer);
        node.topL = std::max<int>(node.topL, layer);
      }
      for (int i = 0; i < edge.route.routelen; i++) {
        const auto& from = grids[i];
        const auto& to = grids[i + 1];
        if (from.layer == to.layer) {
          big_router.updateEdge2DAnd3DUsage(std::min(from.x, to.x),
                                            std::min(from.y, to.y),
                                            std::max(from.x, to.x),
                                            std::max(from.y, to.y),
                                            from.layer + 1,
                                            1,
                                            db_net);
        }
      }
      tree.edges.push_back(std::move(edge));
    }
    Maze3DTestPeer::setTree(big_router, net_id, std::move(tree));
    return net_id;
  };

  // Destination (199, 199) gives remd_cross = 39,999 > INT16_MAX on 200x200.
  const int net2 = add_big_net("big_two_pin",
                               {{0, 0, 0}, {199, 199, 0}},
                               {{0, 1, make_l_path(0, 0, 199, 199)}});
  // Three-pin net exercises multi-pin subtree decoding at remd_cross > 32,767.
  const int net3 = add_big_net(
      "big_three_pin",
      {{0, 0, 0}, {199, 198, 0}, {199, 199, 0}},
      {{0, 1, make_l_path(0, 0, 199, 198)},
       {1, 2, {{199, 198, 0}, {199, 198, 1}, {199, 199, 1}, {199, 199, 0}}}});

  ASSERT_NO_THROW(Maze3DTestPeer::route(
      big_router, {net2, net3}, /*expand=*/1, /*ripup_ub=*/500));

  const StTree routed2 = Maze3DTestPeer::getTree(big_router, net2);
  ASSERT_EQ(routed2.edges.size(), 1);
  const auto& grids2 = routed2.edges[0].route.grids;
  ASSERT_FALSE(grids2.empty());
  EXPECT_EQ(grids2.front().x, 0);
  EXPECT_EQ(grids2.front().y, 0);
  EXPECT_EQ(grids2.back().x, 199);
  EXPECT_EQ(grids2.back().y, 199);
  EXPECT_EQ(routed2.edges[0].len, 398);

  const StTree routed3 = Maze3DTestPeer::getTree(big_router, net3);
  ASSERT_GE(routed3.edges.size(), 2);
  const auto& grids3 = routed3.edges[0].route.grids;
  ASSERT_FALSE(grids3.empty());
  EXPECT_EQ(grids3.front().x, 0);
  EXPECT_EQ(grids3.front().y, 0);
  EXPECT_EQ(grids3.back().x, 199);
  EXPECT_GE(grids3.back().y, 198);
  EXPECT_LE(grids3.back().y, 199);
  EXPECT_EQ(big_router.totalOverflow(), 0);
}

TEST_F(Maze3DTest, EnvelopeBoundsAndEscapeRollbackRestoreExactUsage)
{
  const int net = addDetourNet("env_net", -1.0f);
  const auto env = Maze3DTestPeer::computeEnvelope(*router_, net, 3, 0, 10);
  EXPECT_TRUE(env.active);
  EXPECT_EQ(env.x1, 0);
  EXPECT_EQ(env.x2, kXGrid - 1);
  EXPECT_EQ(env.y1, 0);
  EXPECT_EQ(env.y2, kYGrid - 1);

  const auto inactive
      = Maze3DTestPeer::computeEnvelope(*router_, net, 3, 10, 20);
  EXPECT_FALSE(inactive.active);

  const auto usage_before = Maze3DTestPeer::getUsage(*router_);
  const StTree tree_before = tree(net);
  // Tight guard box smaller than the net's unclamped search region triggers
  // escape detection before resetRegion and rolls back 3D usage cleanly.
  Maze3DNetEnvelope tight_guard{
      .x1 = 0, .x2 = 1, .y1 = 2, .y2 = 2, .active = true};
  EXPECT_TRUE(Maze3DTestPeer::routeNetWithGuardAndRollback(*router_,
                                                           net,
                                                           /*expand=*/3,
                                                           /*ripup_lb=*/0,
                                                           /*ripup_ub=*/10,
                                                           tight_guard));
  EXPECT_EQ(Maze3DTestPeer::getUsage(*router_), usage_before);
  expectRoute(net, tree_before.edges[0].route.grids);
}

TEST_F(Maze3DTest, CoarseDagOrdersOverlappingNets)
{
  const int net0 = addDetourNet("dag_n0", -1.0f);
  const int net1 = addDetourNet("dag_n1", -1.0f);
  const auto dag = Maze3DTestPeer::buildDag(*router_, {net0, net1}, 3, 0, 10);
  ASSERT_EQ(dag.in_degree.size(), 2U);
  EXPECT_EQ(dag.in_degree[0].load(), 0);
  EXPECT_EQ(dag.in_degree[1].load(), 1);
  ASSERT_EQ(dag.adj_head[1] - dag.adj_head[0], 1);
  EXPECT_EQ(dag.adj_targets[dag.adj_head[0]], 1);
}

TEST_F(Maze3DTest, ParallelMultiPinSteinerShiftMatchesSingleThread)
{
  auto run = [&](const int threads) {
    auto* block = odb::dbBlock::create(block_, "par_blk");
    FastRouteCore router(
        db_.get(), &logger_, &registry_, &stt_builder_, nullptr);
    router.setTileSize(100);
    router.setGridsAndLayers(16, 16, 2);
    router.addLayerDirection(0, odb::dbTechLayerDir::HORIZONTAL);
    router.addLayerDirection(1, odb::dbTechLayerDir::VERTICAL);
    router.initEdges();
    router.initAuxVar();
    router.setIncrementalGrt(true);
    router.setNumThreads(threads);
    Maze3DTestPeer::setViaCost(router, 1);
    for (int y = 0; y < 16; y++) {
      for (int x = 0; x < 15; x++) {
        router.setEdgeCapacity(x, y, x + 1, y, 1, 10);
      }
    }
    for (int y = 0; y < 15; y++) {
      for (int x = 0; x < 16; x++) {
        router.setEdgeCapacity(x, y, x, y + 1, 2, 10);
      }
    }
    std::vector<int> net_ids;
    auto add_quad = [&](const char* name, const int ox, const int oy) {
      auto make_pt = [](const int x, const int y, const int layer) -> GPoint3D {
        return {static_cast<int16_t>(x),
                static_cast<int16_t>(y),
                static_cast<int16_t>(layer)};
      };
      auto* db_net = odb::dbNet::create(block, name);
      FrNet* fr_net
          = router.addNet(db_net, false, false, 0, 1, 0, 1, 0, nullptr);
      int net_id = 0;
      bool exists = false;
      router.getNetId(db_net, net_id, exists);
      const std::vector<GPoint3D> pins{make_pt(ox, oy + 1, 0),
                                       make_pt(ox + 2, oy, 0),
                                       make_pt(ox + 2, oy + 2, 0)};
      for (const auto& pin : pins) {
        fr_net->addPin(pin.x, pin.y, pin.layer);
      }
      StTree tree;
      tree.num_terminals = 3;
      const std::vector<GPoint3D> pts{
          pins[0], pins[1], pins[2], make_pt(ox + 1, oy + 1, 0)};
      for (int i = 0; i < 4; i++) {
        if (i < 3) {
          tree.node_to_pin_idx[i] = i;
        }
        TreeNode node{};
        node.x = pts[i].x;
        node.y = pts[i].y;
        node.stackAlias = i;
        node.assigned = true;
        std::ranges::fill(node.nbr, -1);
        std::ranges::fill(node.edge, -1);
        node.botL = pts[i].layer;
        node.topL = pts[i].layer;
        tree.nodes.push_back(node);
      }
      const std::vector<RoutedEdge> edges{
          {0, 3, {make_pt(ox, oy + 1, 0), make_pt(ox + 1, oy + 1, 0)}},
          {3,
           1,
           {make_pt(ox + 1, oy + 1, 0),
            make_pt(ox + 2, oy + 1, 0),
            make_pt(ox + 2, oy + 1, 1),
            make_pt(ox + 2, oy, 1),
            make_pt(ox + 2, oy, 0)}},
          {3,
           2,
           {make_pt(ox + 1, oy + 1, 0),
            make_pt(ox + 1, oy + 1, 1),
            make_pt(ox + 1, oy + 2, 1),
            make_pt(ox + 1, oy + 2, 0),
            make_pt(ox + 2, oy + 2, 0)}}};
      for (const auto& routed_edge : edges) {
        const int edge_id = static_cast<int>(tree.edges.size());
        TreeEdge edge;
        edge.n1 = routed_edge.n1;
        edge.n1a = routed_edge.n1;
        edge.n2 = routed_edge.n2;
        edge.n2a = routed_edge.n2;
        edge.assigned = true;
        edge.len
            = std::abs(routed_edge.grids.front().x - routed_edge.grids.back().x)
              + std::abs(routed_edge.grids.front().y
                         - routed_edge.grids.back().y);
        edge.route.type = RouteType::MazeRoute;
        edge.route.grids = routed_edge.grids;
        edge.route.routelen = static_cast<int>(routed_edge.grids.size()) - 1;
        for (const int vertex_id : {edge.n1, edge.n2}) {
          auto& node = tree.nodes[vertex_id];
          const int layer = vertex_id == edge.n1
                                ? routed_edge.grids.front().layer
                                : routed_edge.grids.back().layer;
          node.nbr[node.nbr_count] = vertex_id == edge.n1 ? edge.n2 : edge.n1;
          node.edge[node.nbr_count++] = edge_id;
          node.eID[node.conCNT] = edge_id;
          node.heights[node.conCNT++] = layer;
        }
        for (int i = 0; i < edge.route.routelen; i++) {
          const auto& pt_a = routed_edge.grids[i];
          const auto& pt_b = routed_edge.grids[i + 1];
          if (pt_a.layer == pt_b.layer) {
            router.updateEdge2DAnd3DUsage(std::min(pt_a.x, pt_b.x),
                                          std::min(pt_a.y, pt_b.y),
                                          std::max(pt_a.x, pt_b.x),
                                          std::max(pt_a.y, pt_b.y),
                                          pt_a.layer + 1,
                                          1,
                                          db_net);
          }
        }
        tree.edges.push_back(std::move(edge));
      }
      Maze3DTestPeer::setTree(router, net_id, std::move(tree));
      router.addAdjustment(ox + 1, oy + 1, ox + 2, oy + 1, 1, 0, true);
      net_ids.push_back(net_id);
    };
    add_quad("q0", 0, 0);
    add_quad("q1", 12, 0);
    add_quad("q2", 0, 12);
    add_quad("q3", 12, 12);
    add_quad("q4", 6, 6);
    add_quad("q5", 6, 6);
    add_quad("q6", 0, 0);
    add_quad("q7", 12, 12);
    add_quad("skip0", 0, 6);
    Maze3DTestPeer::route(router, net_ids);
    std::vector<std::vector<GPoint3D>> routes;
    for (int k = 0; k < 8; k++) {
      for (const auto& edge :
           Maze3DTestPeer::getTree(router, net_ids[k]).edges) {
        routes.push_back(edge.route.grids);
      }
    }
    const int rollbacks = Maze3DTestPeer::lastMaze3DRollbacks(router);
    block->destroy(block);
    return std::tuple{
        Maze3DTestPeer::getUsage(router), std::move(routes), rollbacks};
  };
  const auto [usage_1t, routes_1t, rollbacks_1t] = run(1);
  const auto [usage_4t, routes_4t, rollbacks_4t] = run(4);
  EXPECT_EQ(rollbacks_1t, 0);
  EXPECT_EQ(rollbacks_4t, 0);
  EXPECT_EQ(usage_4t, usage_1t);
  ASSERT_EQ(routes_4t.size(), routes_1t.size());
  for (size_t i = 0; i < routes_1t.size(); i++) {
    ASSERT_EQ(routes_4t[i].size(), routes_1t[i].size());
    for (size_t j = 0; j < routes_1t[i].size(); j++) {
      EXPECT_EQ(routes_4t[i][j].x, routes_1t[i][j].x);
      EXPECT_EQ(routes_4t[i][j].y, routes_1t[i][j].y);
      EXPECT_EQ(routes_4t[i][j].layer, routes_1t[i][j].layer);
    }
  }
}

TEST_F(Maze3DTest, ParallelEnvelopeEscapeRollbackMatchesSingleThread)
{
  // Exercise a multi-pin net whose Steiner shift pushes a subsequent edge's
  // unclamped search box past its optimistic (expand + 1) envelope while other
  // disjoint nets run concurrently, verifying exact rollback and serial replay.
  auto run = [&](const int threads) {
    auto* block = odb::dbBlock::create(block_, "rollback_blk");
    FastRouteCore router(
        db_.get(), &logger_, &registry_, &stt_builder_, nullptr);
    router.setTileSize(100);
    router.setGridsAndLayers(24, 24, 2);
    router.addLayerDirection(0, odb::dbTechLayerDir::HORIZONTAL);
    router.addLayerDirection(1, odb::dbTechLayerDir::VERTICAL);
    router.initEdges();
    router.initAuxVar();
    router.setIncrementalGrt(true);
    router.setNumThreads(threads);
    Maze3DTestPeer::setViaCost(router, 1);
    for (int y = 0; y < 24; y++) {
      for (int x = 0; x < 23; x++) {
        router.setEdgeCapacity(x, y, x + 1, y, 1, 10);
      }
    }
    for (int y = 0; y < 23; y++) {
      for (int x = 0; x < 24; x++) {
        router.setEdgeCapacity(x, y, x, y + 1, 2, 10);
      }
    }
    auto make_pt = [](const int x, const int y, const int layer) -> GPoint3D {
      return {static_cast<int16_t>(x),
              static_cast<int16_t>(y),
              static_cast<int16_t>(layer)};
    };
    auto add_custom_net = [&](const char* name,
                              const std::vector<GPoint3D>& pins,
                              const std::vector<GPoint3D>& pts,
                              const std::vector<RoutedEdge>& edges) {
      auto* db_net = odb::dbNet::create(block, name);
      FrNet* fr_net
          = router.addNet(db_net, false, false, 0, 1, 0, 1, 0, nullptr);
      int net_id = 0;
      bool exists = false;
      router.getNetId(db_net, net_id, exists);
      for (const auto& pin : pins) {
        fr_net->addPin(pin.x, pin.y, pin.layer);
      }
      StTree tree;
      tree.num_terminals = static_cast<int>(pins.size());
      for (int i = 0; i < static_cast<int>(pts.size()); i++) {
        if (i < tree.num_terminals) {
          tree.node_to_pin_idx[i] = i;
        }
        TreeNode node{};
        node.x = pts[i].x;
        node.y = pts[i].y;
        node.stackAlias = i;
        node.assigned = true;
        std::ranges::fill(node.nbr, -1);
        std::ranges::fill(node.edge, -1);
        node.botL = pts[i].layer;
        node.topL = pts[i].layer;
        tree.nodes.push_back(node);
      }
      for (const auto& routed_edge : edges) {
        const int edge_id = static_cast<int>(tree.edges.size());
        TreeEdge edge;
        edge.n1 = routed_edge.n1;
        edge.n1a = routed_edge.n1;
        edge.n2 = routed_edge.n2;
        edge.n2a = routed_edge.n2;
        edge.assigned = true;
        edge.len
            = std::abs(routed_edge.grids.front().x - routed_edge.grids.back().x)
              + std::abs(routed_edge.grids.front().y
                         - routed_edge.grids.back().y);
        edge.route.type = RouteType::MazeRoute;
        edge.route.grids = routed_edge.grids;
        edge.route.routelen = static_cast<int>(routed_edge.grids.size()) - 1;
        for (const int vertex_id : {edge.n1, edge.n2}) {
          auto& node = tree.nodes[vertex_id];
          const int layer = vertex_id == edge.n1
                                ? routed_edge.grids.front().layer
                                : routed_edge.grids.back().layer;
          node.nbr[node.nbr_count] = vertex_id == edge.n1 ? edge.n2 : edge.n1;
          node.edge[node.nbr_count++] = edge_id;
          node.eID[node.conCNT] = edge_id;
          node.heights[node.conCNT++] = layer;
        }
        for (int i = 0; i < edge.route.routelen; i++) {
          const auto& pt_a = routed_edge.grids[i];
          const auto& pt_b = routed_edge.grids[i + 1];
          if (pt_a.layer == pt_b.layer) {
            router.updateEdge2DAnd3DUsage(std::min(pt_a.x, pt_b.x),
                                          std::min(pt_a.y, pt_b.y),
                                          std::max(pt_a.x, pt_b.x),
                                          std::max(pt_a.y, pt_b.y),
                                          pt_a.layer + 1,
                                          1,
                                          db_net);
          }
        }
        tree.edges.push_back(std::move(edge));
      }
      Maze3DTestPeer::setTree(router, net_id, std::move(tree));
      return net_id;
    };

    // Multi-pin net in [10, 11] x [10, 12] (expand=3 => env.x1=6):
    // Block vertical edges at x=8..14 on y=10..11 and y=11..12 so:
    // - edge 0 ((10,10)-(10,11)) detours via (7,10)->(7,11)->(10,11);
    // - edge 1 ((10,11)-(10,12)) connects (10,12)->(7,12)->(7,11) on edge 0,
    //   shifting Steiner node 3 to (7,11);
    // - edge 2 ((7,11)-(11,11)) has xmin=7, enlarge=3 => regionX1=4 < env.x1=6,
    //   triggering envelope escape, rollback, and exact serial replay.
    const std::vector<GPoint3D> m_pins{
        make_pt(10, 10, 0), make_pt(10, 12, 0), make_pt(11, 11, 0)};
    const std::vector<GPoint3D> m_pts{
        m_pins[0], m_pins[1], m_pins[2], make_pt(10, 11, 0)};
    const std::vector<RoutedEdge> m_edges{
        {0,
         3,
         {make_pt(10, 10, 0),
          make_pt(10, 10, 1),
          make_pt(10, 11, 1),
          make_pt(10, 11, 0)}},
        {3,
         1,
         {make_pt(10, 11, 0),
          make_pt(10, 11, 1),
          make_pt(10, 12, 1),
          make_pt(10, 12, 0)}},
        {3, 2, {make_pt(10, 11, 0), make_pt(11, 11, 0)}}};
    const int n_multi = add_custom_net("multi", m_pins, m_pts, m_edges);
    for (int x = 8; x <= 14; x++) {
      router.addAdjustment(x, 10, x, 11, 2, 0, true);
      router.addAdjustment(x, 11, x, 12, 2, 0, true);
    }
    // Disjoint concurrent 2-pin nets in other quadrants + a post-order net near
    // x=4..6 whose edge usage would collide if rollback failed.
    auto add_two_pin = [&](const char* name, int x1, int y1, int x2, int y2) {
      std::vector<GPoint3D> g{make_pt(x1, y1, 0)};
      for (int x = x1 + 1; x <= x2; x++) {
        g.push_back(make_pt(x, y1, 0));
      }
      g.push_back(make_pt(x2, y1, 1));
      for (int y = y1 + 1; y <= y2; y++) {
        g.push_back(make_pt(x2, y, 1));
      }
      g.push_back(make_pt(x2, y2, 0));
      return add_custom_net(name,
                            {make_pt(x1, y1, 0), make_pt(x2, y2, 0)},
                            {make_pt(x1, y1, 0), make_pt(x2, y2, 0)},
                            {{0, 1, g}});
    };
    const int n_far1 = add_two_pin("far1", 0, 0, 2, 2);
    const int n_far2 = add_two_pin("far2", 18, 18, 21, 21);
    const int n_far3 = add_two_pin("far3", 18, 0, 21, 2);
    const int n_near = add_two_pin("near", 4, 10, 6, 12);
    const int n_pad = add_two_pin("pad", 0, 18, 2, 20);
    const std::vector<int> net_ids{
        n_multi, n_far1, n_far2, n_far3, n_near, n_pad};
    Maze3DTestPeer::route(router, net_ids);
    std::vector<std::vector<GPoint3D>> routes;
    for (const int id : net_ids) {
      for (const auto& edge : Maze3DTestPeer::getTree(router, id).edges) {
        routes.push_back(edge.route.grids);
      }
    }
    const int rollbacks = Maze3DTestPeer::lastMaze3DRollbacks(router);
    block->destroy(block);
    return std::tuple{
        Maze3DTestPeer::getUsage(router), std::move(routes), rollbacks};
  };
  const auto [usage_1t, routes_1t, rollbacks_1t] = run(1);
  const auto [usage_4t, routes_4t, rollbacks_4t] = run(4);
  EXPECT_EQ(rollbacks_1t, 0);
  EXPECT_GE(rollbacks_4t, 1);
  EXPECT_EQ(usage_4t, usage_1t);
  ASSERT_EQ(routes_4t.size(), routes_1t.size());
  for (size_t i = 0; i < routes_1t.size(); i++) {
    ASSERT_EQ(routes_4t[i].size(), routes_1t[i].size());
    for (size_t j = 0; j < routes_1t[i].size(); j++) {
      EXPECT_EQ(routes_4t[i][j].x, routes_1t[i][j].x);
      EXPECT_EQ(routes_4t[i][j].y, routes_1t[i][j].y);
      EXPECT_EQ(routes_4t[i][j].layer, routes_1t[i][j].layer);
    }
  }
}

}  // namespace
}  // namespace grt
