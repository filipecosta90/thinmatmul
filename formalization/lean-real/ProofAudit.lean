import Paper
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the transitive dependencies of the statements over Mathlib
and all their local helpers. The core runs its own project-wide audit. -/
set_option maxRecDepth 9500
open Lean in
run_cmd do
  let env ← getEnv
  let expected := #[
    `ActualGains, `Adaptive, `AddressBank, `AddressChartActive, `AddressChartAddress,
    `AddressChartBuild, `AddressChartCore, `AddressChartGrades, `AddressChartIssued, `AddressChartLayout,
    `AddressChartPath, `AddressChartProbe, `AddressChartRibbon, `AddressChartShuffle, `AddressFirst,
    `AddressMany, `AddressPriceAtoms, `AddressPriceAttempt, `AddressPriceBuild, `AddressPriceChosen,
    `AddressPriceCode, `AddressPriceDeck, `AddressPriceEmit, `AddressPriceEval, `AddressPriceFinal,
    `AddressPricePaid, `AddressPriceRows, `AddressPriceScripts, `AddressPriceStep, `AddressScan,
    `AddressTable, `Aspect, `AspectGeometry, `AspectRates, `AspectScale,
    `BitCost, `BodyColumns, `BorderAccounts, `BorderActual, `BorderAlign,
    `BorderArea, `BorderAxes, `BorderBinary, `BorderBlock, `BorderBudget,
    `BorderCalculus, `BorderClimb, `BorderCoarse, `BorderColumns, `BorderColumnsCeil,
    `BorderColumnsLarge, `BorderComplete, `BorderCopies, `BorderCut, `BorderCutoff,
    `BorderDebit, `BorderDimension, `BorderDirectSum, `BorderDiscount, `BorderEvolution,
    `BorderExpectation, `BorderFlow, `BorderGroupLaw, `BorderGuard, `BorderHarvest,
    `BorderIncrement, `BorderInterval, `BorderLead, `BorderLedger, `BorderLogGrid,
    `BorderMarch, `BorderMass, `BorderMerge, `BorderModel, `BorderPairBudget,
    `BorderPairClosed, `BorderPairGuard, `BorderPairLaw, `BorderPairLocal, `BorderPairPath,
    `BorderPairRates, `BorderPairTouch, `BorderParallel, `BorderPartition, `BorderPass,
    `BorderPitch, `BorderPlay, `BorderPosition, `BorderPrecision, `BorderPrefix,
    `BorderRank, `BorderRates, `BorderRatio, `BorderRaw, `BorderRegroup,
    `BorderRestart, `BorderRoute, `BorderSafe, `BorderSchedule, `BorderScore,
    `BorderShape, `BorderSquare, `BorderStack, `BorderStage, `BorderSteps,
    `BorderSuccess, `BorderSupport, `BorderSync, `BorderTelescoping, `BorderTerminal,
    `BorderTiles, `BorderTrack, `BorderVandermonde, `BorderWave, `BorderWidthsCycle,
    `BorderYield, `BoundaryBalanced, `BoundaryCoins, `BoundaryDrift, `BoundaryEffect,
    `BoundaryMean, `BoundaryPair, `BoundaryRate, `BoundaryScale, `BoundarySharp,
    `BoundarySquare, `BoundaryTail, `BoundaryUniform, `BoundaryVariance, `BudgetTransfer,
    `CacheCost, `CascadeBudget, `CascadeCosts, `CascadeLevel, `CascadeStep,
    `CascadeTarget, `CascadeThree, `CatalogAccess, `CatalogBase, `CatalogBounds,
    `CatalogCarry, `CatalogChoose, `CatalogCover, `CatalogErase, `CatalogError,
    `CatalogFixed, `CatalogGrid, `CatalogLevels, `CatalogMenu, `CatalogResult,
    `CatalogRun, `CatalogSearch, `CatalogTable, `CatalogTriples, `ChainActiveRows,
    `ChainAddresses, `ChainBill, `ChainBillBatches, `ChainBillCore, `ChainBlockBill,
    `ChainBook, `ChainBounds, `ChainBudget, `ChainCarry, `ChainCarryActive,
    `ChainChartSpace, `ChainChartSpacePassive, `ChainCharts, `ChainCost, `ChainCount,
    `ChainEdge, `ChainEdgeControl, `ChainEdgeReset, `ChainEdgeShear, `ChainEnd,
    `ChainGroups, `ChainHistory, `ChainInsert, `ChainLive, `ChainLoose,
    `ChainMatrix, `ChainNearly, `ChainNearlyBill, `ChainNearlyLoad, `ChainNearlySlots,
    `ChainNearlySteps, `ChainPacked, `ChainPlainActive, `ChainPlainActiveGroup, `ChainPlainDirect,
    `ChainPlainHistory, `ChainPull, `ChainRaise, `ChainReset, `ChainResetGrades,
    `ChainResetParallel, `ChainResetPassive, `ChainResetPassiveRows, `ChainResetPort, `ChainRouteActual,
    `ChainRouteAfter, `ChainRouteAll, `ChainRouteAt, `ChainRouteAxis, `ChainRouteBoard,
    `ChainRouteBox, `ChainRouteBuild, `ChainRouteChild, `ChainRouteClock, `ChainRouteClose,
    `ChainRouteCoincide, `ChainRouteConsume, `ChainRouteCorner, `ChainRouteCoverage, `ChainRouteDistinct,
    `ChainRouteEnter, `ChainRouteEntry, `ChainRouteExit, `ChainRouteFixed, `ChainRouteFlags,
    `ChainRouteGrid, `ChainRouteGuard, `ChainRouteHeld, `ChainRouteInject, `ChainRouteInventory,
    `ChainRouteInverse, `ChainRouteKeys, `ChainRouteLeave, `ChainRouteLengths, `ChainRouteLive,
    `ChainRouteMatrix, `ChainRouteMeasure, `ChainRouteObserve, `ChainRouteOnly, `ChainRouteOrigins,
    `ChainRoutePass, `ChainRoutePath, `ChainRoutePathAt, `ChainRoutePhase, `ChainRoutePlaced,
    `ChainRoutePlan, `ChainRoutePlayHeld, `ChainRoutePrefix, `ChainRouteProfile, `ChainRouteRaw,
    `ChainRouteReach, `ChainRouteRebuild, `ChainRouteRecord, `ChainRouteRelease, `ChainRouteResidue,
    `ChainRouteSafe, `ChainRouteSegment, `ChainRouteSite, `ChainRouteSlice, `ChainRouteSupport,
    `ChainRouteSweep, `ChainRouteTarget, `ChainRouteTerminal, `ChainRouteTicket, `ChainRouteTiming,
    `ChainRouteTuple, `ChainRouteUnused, `ChainRouteVisit, `ChainRouteWidth, `ChainRouteWindow,
    `ChainRowTrim, `ChainRows, `ChainSplitBits, `ChainSplitOff, `ChainSplitSelected,
    `ChainSplitShape, `ChainStage, `ChainStageActive, `ChainStageActual, `ChainStageBlocks,
    `ChainStageColumns, `ChainStageLegs, `ChainStageLoad, `ChainStagePrefix, `ChainStageRun,
    `ChainStageSingle, `ChainStageStack, `ChainTerminal, `ChainTicket, `ChainTrimPool,
    `ChainWalk, `ChainWhole, `ChainWide, `ChainWindowResult, `ChainWindows,
    `ClearRank, `ClockAddress, `ClockArchive, `ClockBill, `ClockChoose,
    `ClockCount, `ClockGroup, `ClockLayouts, `ClockLive, `ClockProgram,
    `ClockRanked, `ClockRecipe, `ClockRoad, `ClockRoot, `ClockRoute,
    `ClockSeek, `ClockStable, `ClockStorage, `ColumnIndices, `ColumnRange,
    `ColumnUniform, `ColumnXActual, `ColumnXBill, `ColumnXBundle, `ColumnXChain,
    `ColumnXCode, `ColumnXDirections, `ColumnXGrid, `ColumnXProgram, `ColumnXScale,
    `CompactBank, `CompactBound, `CompactPage, `CompactSeed, `CurveAccounts,
    `CurveAggregate, `CurveBudget, `CurveCorrect, `CurveFee, `CurveFinance,
    `CurveGrant, `CurveInterval, `CurveItinerary, `CurveMoves, `CurvePay,
    `CurvePrefix, `CurveReturns, `CurveRoom, `CurveRoute, `CurveRuns,
    `CurveStock, `CurveTable, `CurveTotals, `ExactCopies, `ExactSource,
    `FieldIntegral, `FieldLaunch, `FieldProgram, `FieldRoots, `FieldShapes,
    `FieldSizes, `FieldSpace, `FieldTape, `FineBlocks, `FineCapacity,
    `FineScale, `FineSeed, `FineSetup, `FineSum, `FineTrace,
    `FiniteBook, `FiniteCatalog, `FiniteCompile, `FiniteDebit, `FiniteDebitFrozen,
    `FiniteDebitRun, `FiniteDebitScan, `FiniteExtract, `FiniteLookup, `FiniteMasks,
    `FiniteSeed, `FiniteSlots, `FixedExact, `FixedGapField, `FixedGapPrice,
    `FixedGapRing, `FixedGapScale, `FixedGapSigned, `FixedGapWidth, `FixedResidue,
    `FixedResult, `FixedTape, `FixedThin, `FixedWide, `FixedWidth,
    `Flex, `FlexAPI, `FlexBalance, `FlexControl, `FlexCorrect,
    `FlexEnds, `FlexEndsInitial, `FlexEndsRoom, `FlexEndsSides, `FlexEndsWidth,
    `FlexFront, `FlexScale, `FullCatalog, `FullClock, `FullGenerator,
    `FullLedger, `FullMachine, `FullRequest, `FullSearch, `FullShelf,
    `FullStation, `FullTransfer, `FullWork, `GapCircuit, `GapCosts,
    `GapCutoff, `GapIntegerBound, `GapIntegerFloor, `GapIntegerRank, `GapRankSource,
    `GapRankThin, `GapRectangular, `GapScale, `GapUniform, `GapUniversal,
    `GlobalBorderAccount, `GlobalBorderAll, `GlobalBorderBudget, `GlobalBorderCopies, `GlobalBorderCore,
    `GlobalBorderDot, `GlobalBorderEarnedSize, `GlobalBorderGroups, `GlobalBorderJobs, `GlobalBorderPair,
    `GlobalBorderPayment, `GlobalBorderPrescribed, `GlobalBorderScale, `GlobalBorderScript, `GlobalBorderShape,
    `GlobalBorderWalk, `GlobalBorderWidth, `GradeBoard, `GradeBoardCost, `GradeCenter,
    `GradeCenterCost, `GradeGrid, `GradeGridActual, `GradeGridLimit, `GradeGridPaid,
    `GradeGridProgram, `GradeLaw, `GradeMeter, `GradeMeterActual, `GradeMeterCompute,
    `GradeMeterCost, `GradeMeterFlat, `GradeMeterRadix, `GradeMeterRoots, `GradeMeterRows,
    `GradeMeterTraffic, `GradeParts, `GradeRunParts, `GradeWindow, `GradeWindowFrame,
    `GradeWindowList, `GradeWindowPrice, `GradeWindowRun, `GradeWrites, `GradedSlots,
    `GroupLoaders, `GroupRefresh, `GroupRefreshAll, `GroupRefreshAtoms, `GroupRefreshClock,
    `GroupRefreshComparison, `GroupRefreshEvolve, `GroupRefreshFixed, `GroupRefreshGlobal, `GroupRefreshMass,
    `GroupRefreshMatched, `GroupRefreshOccupation, `GroupRefreshPair, `GroupRefreshPartition, `GroupRefreshPotential,
    `GroupRefreshPredict, `GroupRefreshRare, `GroupRefreshRaw, `GroupRefreshScalar, `GroupRefreshScale,
    `GroupRefreshSchedule, `GroupRefreshScript, `GroupRefreshSecond, `GroupRefreshSlice, `GroupRefreshSlots,
    `GroupRefreshTail, `GroupRefreshTarget, `GroupRefreshUnion, `GroupRefreshWindow, `GroupRefreshWinner,
    `GroupSize, `GroupSizeBoundary, `GroupSizeCarry, `GroupSizeChain, `GroupedWidth,
    `GrowAdvance, `GrowBase, `GrowBelow, `GrowDeficit, `GrowForest,
    `GrowForestInitial, `GrowForestScale, `GrowInduct, `GrowInductDef, `GrowLaunch,
    `GrowLimit, `GrowPay, `GrowPaySize, `GrowPaySizeLoss, `GrowPower,
    `GrowPrecision, `GrowResult, `GrowReward, `GrowRun, `GrowSchedule,
    `GrowSchedulePlan, `GrowScheduleSeed, `GrowSetup, `GrowSetupPrice, `GrowSetupRoom,
    `GrowSetupSize, `GrowSharp, `GrowSharpCost, `GrowSharpDef, `GrowSurplus,
    `GrowTop, `GrowTopCost, `GrowTopDef, `GrowTrace, `GrowValue,
    `GrowYield, `GuardedDebit, `GuardedGap, `GuardedGrade, `GuardedLevels,
    `GuardedPage, `GuardedPageApply, `GuardedPageCode, `GuardedPageReady, `GuardedPageRun,
    `GuardedPageSearch, `GuardedPageShared, `GuardedReady, `GuardedSearch, `GuardedTrials,
    `HistoryMask, `HistoryMaskEvaluation, `HistoryMaskPulse, `HistoryMaskTerms, `HistoryMaskWord,
    `HistorySchedule, `HistoryScheduleActual, `HistoryScheduleBlocks, `HistoryScheduleChain, `HistoryScheduleProbe,
    `HistoryScheduleRoom, `InitialHeights, `InitialInterface, `InputAligned, `InputBits,
    `InputCoded, `InputColumn, `InputLast, `InputOptimal, `InputProbe,
    `InputRate, `InputWords, `IntegerChoice, `IntegerChoiceBits, `IntegerChoiceCurved,
    `IntegerChoicePrincipal, `IntegerChoiceRoute, `IntegerChoiceThin, `IntegerChoiceWitness, `IntegerKernel,
    `IntegerKernelActual, `IntegerKernelColumns, `IntegerKernelDigit, `IntegerKernelExact, `IntegerKernelFile,
    `IntegerKernelPages, `IntegerKernelRaw, `IntegerKernelTest, `IntegerKernelValues, `IntegerScale,
    `IntegerScaleAccuracy, `IntegerScaleBudget, `IntegerScaleDigits, `IntegerScaleDispatch, `IntegerScaleFinal,
    `IntegerScaleGap, `IntegerScaleGeometry, `IntegerScaleLayout, `IntegerScaleSelection, `IntegerScaleSigned,
    `IntegerScaleStep, `IntegerScaleThree, `IntegralActual, `IntegralAlgebra, `IntegralBody,
    `IntegralHeight, `IntegralInitial, `IntegralInput, `IntegralMerge, `IntegralOrders,
    `IntegralPacked, `IntegralPackedChain, `IntegralPlain, `IntegralProject, `IntegralRank,
    `IntegralReservations, `IntegralRootSteps, `IntegralShortList, `IntegralSpare, `IntegralSpareSteps,
    `Inventory, `KernelCost, `KernelCostActual, `KernelCostColumns, `KernelCostDigit,
    `KernelCostRaw, `KernelCostTest, `KernelCostValues, `LateBand, `LateChunks,
    `LateRetire, `LateSavings, `LedgerFull, `LedgerRoots, `LedgerRoute,
    `LedgerScales, `LinearConstruction, `ListGeometry, `LiveAddresses, `LiveAdvance,
    `LiveAligned, `LiveArrange, `LiveArrangeBase, `LiveAssign, `LiveAttempt,
    `LiveAxes, `LiveBack, `LiveBank, `LiveBegin, `LiveBeginPosition,
    `LiveBlock, `LiveBoard, `LiveBook, `LiveBridge, `LiveCached,
    `LiveChains, `LiveCharge, `LiveChart, `LiveChronology, `LiveClock,
    `LiveClosed, `LiveCompare, `LiveCrop, `LiveCross, `LiveCut,
    `LiveDebit, `LiveDeck, `LiveDeckSplit, `LiveDigits, `LiveDone,
    `LiveDots, `LiveEarly, `LiveEnd, `LiveEntry, `LiveExit,
    `LiveExtent, `LiveFactors, `LiveFast, `LiveFinish, `LiveFlags,
    `LiveForecast, `LiveFrames, `LiveFront, `LiveFund, `LiveGrade,
    `LiveGroup, `LiveGuard, `LiveHeights, `LiveHistory, `LiveHit,
    `LiveInPlace, `LiveInPlaceStep, `LiveInput, `LiveInside, `LiveJobs,
    `LiveJournal, `LiveKept, `LiveLand, `LiveLayer, `LiveLayers,
    `LiveLayouts, `LiveLift, `LiveLocation, `LiveLoop, `LiveMapSite,
    `LiveMapped, `LiveMarked, `LiveMaterialize, `LiveModel, `LiveNames,
    `LiveOne, `LiveOpenWindow, `LiveOpening, `LiveOrdered, `LiveOutside,
    `LivePageBits, `LivePages, `LivePaired, `LivePart, `LivePartEntry,
    `LivePath, `LivePathLoss, `LivePathSize, `LivePay, `LivePhysical,
    `LivePorts, `LivePosition, `LivePrefix, `LivePrepend, `LivePrice,
    `LiveProduct, `LiveReader, `LiveRectangle, `LiveReplay, `LiveReserve,
    `LiveResult, `LiveReturn, `LiveRing, `LiveRow, `LiveRowCells,
    `LiveSeed, `LiveSegment, `LiveSelect, `LiveSequence, `LiveSeries,
    `LiveShell, `LiveSpool, `LiveSpots, `LiveSpotsCover, `LiveStack,
    `LiveStart, `LiveStation, `LiveStep, `LiveStop, `LiveSuccess,
    `LiveSuffix, `LiveTables, `LiveTags, `LiveTerminal, `LiveTick,
    `LiveTicketPath, `LiveTickets, `LiveTimed, `LiveTurn, `LiveUnwind,
    `LiveUpper, `LiveUsed, `LiveWalk, `LiveWeave, `LiveWindows,
    `LowerArea, `MarkBox, `MarkChild, `MarkClose, `MarkDelivered,
    `MarkDigits, `MarkPorts, `MarkReader, `MarkRoute, `MarkWidths,
    `MeshArgs, `MeshArrays, `MeshAssemble, `MeshBatch, `MeshBilling,
    `MeshBound, `MeshBudget, `MeshCatalog, `MeshCells, `MeshCheck,
    `MeshChoose, `MeshClock, `MeshColumns, `MeshCut, `MeshDecode,
    `MeshDepth, `MeshDimensionsPaid, `MeshEmit, `MeshEmitLayers, `MeshEmitRate,
    `MeshEmitWire, `MeshEncode, `MeshEnumerate, `MeshEnvelope, `MeshFamily,
    `MeshFee, `MeshFourier, `MeshFuel, `MeshGenerate, `MeshGroups,
    `MeshGrowth, `MeshGuard, `MeshInitial, `MeshInterface, `MeshInvoice,
    `MeshIssued, `MeshJoin, `MeshJoint, `MeshJointBilling, `MeshJointBound,
    `MeshJointDeck, `MeshJointTable, `MeshLayout, `MeshLayoutActual, `MeshLayoutChain,
    `MeshLayoutPaid, `MeshMatch, `MeshMeter, `MeshMove, `MeshNormalize,
    `MeshOne, `MeshOrders, `MeshParse, `MeshParts, `MeshPerturb,
    `MeshPlan, `MeshPolynomial, `MeshPrice, `MeshReaderTotal, `MeshReaders,
    `MeshRecords, `MeshReplay, `MeshReplayCost, `MeshReplayData, `MeshReplayPage,
    `MeshReplayRun, `MeshResult, `MeshRoom, `MeshRound, `MeshRouteSizes,
    `MeshRules, `MeshScales, `MeshScan, `MeshScanAccess, `MeshScanClock,
    `MeshScanGuard, `MeshScanRegister, `MeshScanSchedule, `MeshScanSizes, `MeshScanTape,
    `MeshScript, `MeshSeek, `MeshSpectral, `MeshSplit, `MeshStations,
    `MeshSupply, `MeshTable, `MeshTokens, `MeshTwiddle, `MeshVisitTree,
    `MeshVisits, `MeshWork, `MoveOrder, `OcCuts, `OcFair,
    `OcFairCore, `OcLowerTail, `OcMulti, `OcMultiBounds, `OcMultiLaw,
    `OcMultiStart, `OcRuns, `OcShortfall, `OcStart, `OneGridFinal,
    `OneGridFormula, `OneGridLimits, `OneGridMaps, `OneGridWitness, `OrderCoeff,
    `OrderCommon, `OrderCyclic, `OrderDigits, `OrderDigitsCost, `OrderEuclid, `OrderLinear, `OrderReduce,
    `OrderSample, `OrderScale, `OrderSelect, `OrderSpecialize, `OrderSupply, `OrderTallies, `OrderVolume,
    `OriginalInputs, `OriginalReader, `OriginalScale, `OuterActual, `OuterAdvance,
    `OuterApply, `OuterCompare, `OuterEmpty, `OuterFirst, `OuterGroup,
    `OuterLicensed, `OuterLift, `OuterMeter, `OuterOrder, `OuterPaid,
    `OuterScan, `OuterTable, `OuterTag, `OuterTuple, `PackedRows,
    `PackedStart, `PackingComplete, `PaddedTransforms, `PairCommon, `PairJoint,
    `PairMoments, `PairPrecise, `Panel, `Paper, `PathHeight,
    `PlaceActual, `PlaceFields, `PlaceLimit, `PlaceLoad, `PlaceMask,
    `PlaceNumber, `PlacePrefix, `PlaceRank, `PlaceSlot, `PlaceStream,
    `PlaceWire, `PlaceWireActual, `PlaceWireBudget, `PlaceWireCapacity, `PlaceWireChain,
    `PlaceWireClock, `PlaceWireComplete, `PlaceWireCost, `PlaceWireCount, `PlaceWireEquality,
    `PlaceWireGroup, `PlaceWireItinerary, `PlaceWireLaneChain, `PlaceWireLaneRows, `PlaceWireLanes,
    `PlaceWireLedger, `PlaceWireLookup, `PlaceWireMark, `PlaceWireOrder, `PlaceWireOrderAt,
    `PlaceWireOuter, `PlaceWirePages, `PlaceWirePoly, `PlaceWirePoolFlow, `PlaceWirePoolLedger,
    `PlaceWirePoolProduct, `PlaceWirePoolTicket, `PlaceWirePrepare, `PlaceWireQuery, `PlaceWireRead,
    `PlaceWireReturn, `PlaceWireRoom, `PlaceWireScan, `PlaceWireSize, `PlaceWireStep,
    `PlaceWireTags, `PlaceWireTransport, `PlaceWireTransportLedger, `PlaceWireTransportStart, `PlaceWireTransportWalk,
    `PlaceWireUniform, `PlainCost, `PlainInput, `PlainLimits, `PlainPacketComputed,
    `PlainPacketRepair, `PlainTransfer, `PointInterpolation, `PowerActual, `PowerCharge, `PowerClock,
    `PowerComb, `PowerConnect, `PowerDebit, `PowerExact, `PowerGuard,
    `PowerHeight, `PowerInstall, `PowerJoined, `PowerLeaves, `PowerPass,
    `PowerPath, `PowerPortBound, `PowerPositive, `PowerPrecise, `PowerProjection,
    `PowerRegGuard, `PowerRoute, `PowerRow, `PowerScore, `PowerSides,
    `PowerStop, `PowerTariff, `PowerTotal, `PowerTransfer, `PowerWires,
    `PrintActual, `PrintAxes, `PrintBoard, `PrintBranch, `PrintChain,
    `PrintCharts, `PrintEmbed, `PrintGrid, `PrintInstall, `PrintJoined,
    `PrintMachine, `PrintMask, `PrintMatrix, `PrintParallel, `PrintParts,
    `PrintPassive, `PrintPorts, `PrintProgram, `PrintReset, `PrintSelection,
    `PrintShort, `PrintTiming, `Progress, `ProgressTrail, `ProgressTurn,
    `RamAccount, `RamAccountLast, `RamAmplify, `RamBackend, `RamBasis,
    `RamBits, `RamBoundary, `RamCapacity, `RamCell, `RamCharged,
    `RamChip, `RamCode, `RamCollapse, `RamComputed, `RamContraction,
    `RamCost, `RamCurved, `RamCut, `RamDeadline, `RamDebited,
    `RamDesign, `RamDigits, `RamEvaluate, `RamExpand, `RamFactory,
    `RamFallback, `RamField, `RamFill, `RamFlatCopies, `RamFlatCost,
    `RamFlatDeploy, `RamFlatGrowth, `RamFlatLabels, `RamFlatMasks, `RamFlatMeter,
    `RamFlatPanel, `RamFlatPass, `RamFlatRegisters, `RamFlatRepeat, `RamFlatReplay,
    `RamFlatRoutes, `RamFlatRoutingCost, `RamFlatSchedule, `RamFlatSetup, `RamFlatSize,
    `RamFlatStage, `RamGapBase, `RamGapClock, `RamGapRate, `RamGapRates,
    `RamGenerator, `RamGenerators, `RamGuard, `RamIO, `RamInstall,
    `RamInstructions, `RamInteger, `RamIntegerSource, `RamLanes, `RamLast,
    `RamLastComputed, `RamLastDeadline, `RamLastFactory, `RamLastShape, `RamLog,
    `RamMachine, `RamMeasured, `RamMetered, `RamMonic, `RamNamed,
    `RamNamedBill, `RamOffer, `RamOrders, `RamOrdersRun, `RamPacked,
    `RamPolynomial, `RamPortBasis, `RamPortBatch, `RamPortBody, `RamPortDeliver,
    `RamPortJoin, `RamPortLive, `RamPortMatch, `RamPortOutput, `RamPortPass,
    `RamPortPrice, `RamPortProject, `RamPortRaw, `RamPortStack, `RamPortWiring,
    `RamPower, `RamProbe, `RamProbeArchive, `RamProbeArray, `RamProbeBank,
    `RamProbeFrame, `RamProbePackets, `RamProbePaid, `RamProbePanel, `RamProbeScan,
    `RamProbeTiles, `RamProbeView, `RamProduct, `RamProduction, `RamRead,
    `RamRecord, `RamReduce, `RamRegistered, `RamRoom, `RamRoot,
    `RamRoots, `RamScaled, `RamScoreRat, `RamScriptGap, `RamScriptLast,
    `RamScriptSetup, `RamScriptTime, `RamSearch, `RamSerialize, `RamSetup,
    `RamSigned, `RamSignedProgram, `RamStraight, `RamThinBounds, `RamThinCircuit,
    `RamThinFactor, `RamThinRatio, `RamThinRound, `RamThinRun, `RamThinShapes,
    `RamTile, `RamUnary, `RamVector, `RamVerify, `RamWide,
    `RamWireAllowance, `RamWireArchive, `RamWireBits, `RamWireCost, `RamWireFrame,
    `RamWireFreeze, `RamWireFreezeBanks, `RamWireFreezeIngress, `RamWireFreezeNames, `RamWireFreezePorts,
    `RamWireFreezeRaw, `RamWireFreezeScript, `RamWireFreezeSource, `RamWireImage, `RamWireMachine,
    `RamWireMemory, `RamWireReplay, `RamWireStorage, `RamWireStream, `RamWireTable,
    `RamWrite, `RankDelivery, `RankLower, `RankTape, `RateData,
    `RationalGrades, `RationalShear, `RationalStop, `RationalStopAlphabet, `RationalStopBill,
    `RationalStopData, `RationalStopFill, `RationalStopFinal, `RationalStopInteger, `RationalStopPlan,
    `RationalStopRead, `RationalStopTests, `RationalStopVisits, `RationalStopWork, `RationalWindow,
    `RawAPI, `RawAdder, `RawBand, `RawBank, `RawBaseInputs,
    `RawBatch, `RawBits, `RawCast, `RawCost, `RawCutoff,
    `RawEncoder, `RawEncoderBuild, `RawEncoderCombine, `RawEncoderGraph, `RawEncoderProgram,
    `RawEncoderShift, `RawFirst, `RawFirstBounds, `RawLaunch, `RawLayers,
    `RawLimits, `RawLook, `RawMany, `RawOrders, `RawPacket,
    `RawPeel, `RawPeelPlan, `RawPeelRows, `RawPeelSolve, `RawPeelTest,
    `RawPrepared, `RawQuery, `RawRepair, `RawRepairBasis, `RawRepairPick,
    `RawRepairPlan, `RawRepairRun, `RawResult, `RawScanSize, `RawSelected,
    `RawSpec, `RawStage, `RawStreams, `RawSupply, `RawTable,
    `RawTotal, `ReaderBlock, `ReadersComplete, `ReadersCompleteFinal, `ReadersCompleteMap,
    `ReadersCompletePower, `ReadersCompleteSeed, `RealBalance, `RealMarked, `RefreshBound,
    `RefreshCoarse, `RefreshCode, `RefreshCost, `RefreshCuts, `RefreshDiscount,
    `RefreshDuration, `RefreshExact, `RefreshExclusive, `RefreshFee, `RefreshFlag,
    `RefreshLaw, `RefreshMarks, `RefreshPair, `RefreshPoint, `RefreshRow,
    `RefreshShuffle, `RefreshSolid, `RefreshSuccess, `RefreshTotal, `RefreshTrials,
    `RefreshWeight, `RefreshWords, `RegBank, `RegPrices, `RegProof,
    `RegRender, `RegRepair, `RegResult, `RegScan, `RegSketch,
    `RegStage, `RegTrace, `RegVector, `ResidueApplication, `ResidueAxis,
    `ResidueBridge, `ResidueCost, `ResidueEval, `ResidueFinish, `ResidueFinishXActual,
    `ResidueFinishXActualWires, `ResidueFinishXAddress, `ResidueFinishXAll, `ResidueFinishXAxis, `ResidueFinishXBoundary,
    `ResidueFinishXBuild, `ResidueFinishXBundle, `ResidueFinishXCRT, `ResidueFinishXCRTPaid, `ResidueFinishXCRTPrice,
    `ResidueFinishXCharge, `ResidueFinishXChildren, `ResidueFinishXColumns, `ResidueFinishXConnected, `ResidueFinishXCost,
    `ResidueFinishXDegree, `ResidueFinishXDigits, `ResidueFinishXDraw, `ResidueFinishXDuplicate, `ResidueFinishXFields,
    `ResidueFinishXFrame, `ResidueFinishXFrameFee, `ResidueFinishXFramePaid, `ResidueFinishXGrid, `ResidueFinishXGridBuild,
    `ResidueFinishXIndex, `ResidueFinishXIssue, `ResidueFinishXKeys, `ResidueFinishXLookup, `ResidueFinishXMask,
    `ResidueFinishXNormal, `ResidueFinishXNumber, `ResidueFinishXPaid, `ResidueFinishXParts, `ResidueFinishXPlace,
    `ResidueFinishXPlot, `ResidueFinishXPorts, `ResidueFinishXPrinted, `ResidueFinishXRates, `ResidueFinishXReplay,
    `ResidueFinishXReserve, `ResidueFinishXRoute, `ResidueFinishXRouted, `ResidueFinishXRun, `ResidueFinishXScalar,
    `ResidueFinishXScan, `ResidueFinishXSerial, `ResidueFinishXShort, `ResidueFinishXShortPaid, `ResidueFinishXTabFee,
    `ResidueFinishXTabGroups, `ResidueFinishXTabPrice, `ResidueFinishXTable, `ResidueFinishXUniform, `ResidueIdentity,
    `ResidueLayout, `ResidueLayoutIO, `ResidueLayoutSpace, `ResidueLight, `ResidueLog,
    `ResiduePaid, `ResiduePair, `ResiduePower, `ResiduePrice, `ResidueRoots,
    `ResidueSafe, `ResidueSelect, `ResidueSelectAxis, `ResidueSelectBatch, `ResidueSelectOutput,
    `ResidueSelectPart, `ResidueSelectScan, `ResidueSelectSteps, `ResidueSyntax, `ResidueTrace,
    `RootArray, `RootCompletion, `RootJob, `RootLeft, `RootLinear,
    `RootProgram, `RootSlices, `RouteAccess, `RouteActive, `RouteAgree,
    `RouteAxes, `RouteBalance, `RouteBatch, `RouteCanon, `RouteCell,
    `RouteChoice, `RouteCodes, `RouteColumns, `RouteCompanions, `RouteCompiled,
    `RouteComplete, `RouteCoverage, `RouteDeck, `RouteDense, `RouteDigest,
    `RouteEyes, `RouteFace, `RouteFamily, `RouteFlatten, `RouteFlow,
    `RouteFrame, `RouteHeight, `RouteHeightTest, `RouteHeights, `RouteHeld,
    `RouteInventory, `RouteJob, `RouteKernel, `RouteKeys, `RouteLayer,
    `RouteLive, `RouteLocated, `RouteLower, `RouteMatch, `RouteMatches,
    `RouteMeasure, `RoutePairs, `RoutePath, `RoutePhase, `RoutePhysical,
    `RoutePlain, `RoutePlay, `RoutePoint, `RouteProduct, `RouteProject,
    `RouteRails, `RouteRanked, `RouteRaw, `RouteReindex, `RouteRotate,
    `RouteRows, `RouteRowsLive, `RouteSheet, `RouteShelf, `RouteSimulates,
    `RouteSpectators, `RouteStack, `RouteStamp, `RouteStep, `RouteTable,
    `RouteTest, `RouteTick, `RouteTracks, `RouteTransport, `RouteTransportCell,
    `RouteTree, `RouteTrim, `RouteTurn, `RouteUnpack, `RouteValues,
    `RouteVectors, `RouteWiden, `RunArea, `RunAreaTotal, `RunLoans,
    `RunReceipts, `RunTicket,
    `ScanBill, `ScanCoeff, `ScanGeneral, `ScanLayers, `ScanMass,
    `ScanPacket, `ScanReadback, `ScanRun, `ScanTensor, `Scans, `SeedAct, `SeedAlmost,
    `SeedArrange, `SeedBody, `SeedBoot, `SeedBuilt, `SeedCarry,
    `SeedChain, `SeedChart, `SeedCoded, `SeedCodes, `SeedCost,
    `SeedCut, `SeedDecision, `SeedDiagonal, `SeedEmit, `SeedEnd,
    `SeedEngine, `SeedFinish, `SeedGrades, `SeedGrid, `SeedInput,
    `SeedInstall, `SeedInvoice, `SeedJoin, `SeedLabels, `SeedLaunch,
    `SeedLedger, `SeedLoop, `SeedMake, `SeedMeter, `SeedModel,
    `SeedMove, `SeedOrder, `SeedOrders, `SeedPaid, `SeedPayload,
    `SeedPolicy, `SeedPorts, `SeedRaise, `SeedRaster, `SeedRead,
    `SeedReaders, `SeedRelay, `SeedReplay, `SeedRibbon, `SeedRuntime,
    `SeedSchedules, `SeedScreen, `SeedSupply, `SeedTemplate, `SeedTerminal,
    `SeedToll, `SeedTrimmed, `SeedUpdates, `SeedValidate, `SeedVector,
    `SeedView, `SeedWalk, `SeedWhole, `SeedWidths, `SeedWord,
    `SeedWrap, `Shape, `SharpGains, `ShortGrouping, `ShortListScale,
    `SingleFactor, `SliceAction, `SmoothOrders, `StartClear, `StartExport,
    `StartIndex, `StartPorts, `StartProgram, `StartRibbon, `StartRows,
    `StartScale, `StartSegment, `StartShear, `StoppedInput, `StoreFields,
    `StoreImage, `StorePayload, `StoreReader, `StoreReplay, `Straight,
    `StraightActive, `StraightAdjoint, `StraightAlgebraBook, `StraightAlgebraClears, `StraightAlgebraCost,
    `StraightAlgebraDebit, `StraightAlgebraDebitCoeffs, `StraightAlgebraDebitPaths, `StraightAlgebraDebitSource, `StraightAlgebraDots,
    `StraightAlgebraEmit, `StraightAlgebraFlat, `StraightAlgebraLabels, `StraightAlgebraPass, `StraightAlgebraPaths,
    `StraightAlgebraProducts, `StraightAlgebraProjection, `StraightAnswerCode, `StraightAppend, `StraightArrange,
    `StraightArray, `StraightAspect, `StraightAssemble, `StraightAugment, `StraightBasic,
    `StraightBatch, `StraightBatchCode, `StraightBatched, `StraightBatches, `StraightBill,
    `StraightBind, `StraightBuild, `StraightCap, `StraightCatalog, `StraightCatalogBase,
    `StraightCatalogBatch, `StraightCatalogSampler, `StraightCatalogSize, `StraightCatalogTests, `StraightCatalogWork,
    `StraightCombine, `StraightCompile, `StraightCoordinate, `StraightCoordinateMachine, `StraightCost,
    `StraightCurved, `StraightDecode, `StraightDecoder, `StraightDepth, `StraightEmit,
    `StraightEncoder, `StraightEvents, `StraightExamples, `StraightFace, `StraightFamily,
    `StraightFinal, `StraightFlatten, `StraightFork, `StraightFront, `StraightGreedy,
    `StraightIndependent, `StraightItinerary, `StraightLayers, `StraightLayersCode, `StraightLong,
    `StraightMapMerge, `StraightMarginal, `StraightMarginalCode, `StraightMasks, `StraightMatrix,
    `StraightMerge, `StraightNarrow, `StraightNet, `StraightOrder, `StraightOrders,
    `StraightOrient, `StraightPack, `StraightPacketCode, `StraightPanel, `StraightPanelEmit,
    `StraightPanels, `StraightPeel, `StraightPermute, `StraightPlainSource, `StraightPositive,
    `StraightPowered, `StraightPowers, `StraightProduce, `StraightProduct, `StraightProjection,
    `StraightRates, `StraightReady, `StraightRealize, `StraightRecord, `StraightRecursiveCost,
    `StraightRename, `StraightReorient, `StraightRepair, `StraightReverse, `StraightRight,
    `StraightRoots, `StraightRootsAll, `StraightRootsEntry, `StraightRootsLoad, `StraightRootsRun,
    `StraightRoute, `StraightRouteCode, `StraightSampler, `StraightScan, `StraightScanCode,
    `StraightScript, `StraightSeed, `StraightSeedCode, `StraightSelection, `StraightShrink,
    `StraightSim, `StraightSimultaneous, `StraightSource, `StraightSourceCode, `StraightSourceDebitActual,
    `StraightSourceDebitBank, `StraightSourceDebitBase, `StraightSourceDebitFirst, `StraightSourceDebitProject, `StraightSourceDebitRepair,
    `StraightSourceDebitRow, `StraightSourceDebitScales, `StraightSourceDebitScan, `StraightSourceDebitSize, `StraightSourceDebitStage,
    `StraightSourceDebitTable, `StraightSourceDebitVector, `StraightSquare, `StraightSteps, `StraightStopped,
    `StraightTensor, `StraightTicket, `StraightTileCode, `StraightTiles, `StraightTiling,
    `StraightTotal, `StraightTotalCost, `StraightTray, `StraightTrayCost, `StraightTrayEmit,
    `StraightTrialBudget, `StraightTrials, `StraightUniformPacket, `StraightUniversal, `StraightWalk,
    `StraightWeighted, `StripAPI, `StripBaseBounds, `StripFinalBlocks, `StripNumerics,
    `StripTensor, `SymmetricList, `Theorem11, `ThinMatmulReal, `ThreeRun,
    `TiltAccount, `TiltAgreement, `TiltApply, `TiltArea, `TiltAreaBits,
    `TiltAreaRuns, `TiltAreaTotal, `TiltBasics, `TiltBatch, `TiltBill,
    `TiltBillSum, `TiltBilled, `TiltBinomial, `TiltBoundary, `TiltBoundaryLog,
    `TiltBoundaryRank, `TiltBoundaryStep, `TiltCarry, `TiltCascade, `TiltCascadeBase,
    `TiltChoice, `TiltClock, `TiltComplete, `TiltDebt, `TiltDirect,
    `TiltDirectBase, `TiltDirectBezout, `TiltDirectBounds, `TiltDirectBudget, `TiltDirectCalls,
    `TiltDirectCompact, `TiltDirectExtra, `TiltDirectFirst, `TiltDirectGcd, `TiltDirectJoint,
    `TiltDirectLabel, `TiltDirectLimit, `TiltDirectList, `TiltDirectLive, `TiltDirectLoad,
    `TiltDirectMatrix, `TiltDirectMeter, `TiltDirectNames, `TiltDirectNetwork, `TiltDirectPage,
    `TiltDirectPorts, `TiltDirectPower, `TiltDirectRecord, `TiltDirectScales, `TiltDirectSides,
    `TiltDirectSparse, `TiltDirectStreams, `TiltDirectTables, `TiltDirectTensor, `TiltDirectTotal,
    `TiltDirectTraversal, `TiltDirectVectors, `TiltDirectWrite, `TiltEmit, `TiltEndpoint,
    `TiltEngine, `TiltEntrance, `TiltEntry, `TiltExecute, `TiltExplore,
    `TiltFactory, `TiltFactoryBalance, `TiltFactoryBase, `TiltFactoryBody, `TiltFactoryCalendar,
    `TiltFactoryCall, `TiltFactoryCharge, `TiltFactoryColumn, `TiltFactoryDimensions, `TiltFactoryEngine,
    `TiltFactoryExtract, `TiltFactoryGroups, `TiltFactoryGuard, `TiltFactoryJobs, `TiltFactoryLedger,
    `TiltFactoryOrder, `TiltFactoryPaid, `TiltFactoryPass, `TiltFactoryPlain, `TiltFactoryPlainIdentity,
    `TiltFactoryPlainRows, `TiltFactoryPolicy, `TiltFactoryPolicyCharge, `TiltFactoryRead, `TiltFactoryReceipt,
    `TiltFactoryRender, `TiltFactoryRoute, `TiltFactoryRun, `TiltFactoryScores, `TiltFactoryStorage,
    `TiltFactoryTotal, `TiltFactoryTravel, `TiltFactoryTurnCost, `TiltFactoryTurns, `TiltFactoryView,
    `TiltFees, `TiltFill, `TiltFillAt, `TiltFillBase, `TiltFillFloor,
    `TiltFillSides, `TiltFirst, `TiltFootprint, `TiltFunding, `TiltGains,
    `TiltGenerate, `TiltInvoice, `TiltLedger, `TiltList, `TiltMesh,
    `TiltMeshAlign, `TiltMeshBranch, `TiltMeshColumn, `TiltMeshCompiler, `TiltMeshEmit,
    `TiltMeshFamily, `TiltMeshGrid, `TiltMeshGridX, `TiltMeshGroup, `TiltMeshLayers,
    `TiltMeshLoad, `TiltMeshNarrow, `TiltMeshOrders, `TiltMeshOrient, `TiltMeshPlay,
    `TiltMeshPost, `TiltMeshRank, `TiltMeshRoots, `TiltMeshRun, `TiltMeshSheet,
    `TiltMeshTake, `TiltMeshUnroll, `TiltMeshWalk, `TiltMeter, `TiltOrdinary,
    `TiltPacked, `TiltPerformance, `TiltPick, `TiltPlace, `TiltPlain,
    `TiltPowered, `TiltPrice, `TiltProgram, `TiltProjection, `TiltRates,
    `TiltReach, `TiltReceipts, `TiltResult, `TiltRewrap, `TiltRows,
    `TiltSafe, `TiltSquare, `TiltStamp, `TiltSupply, `TiltTight,
    `TiltTotal, `TiltTrace, `TiltVolume, `TiltWideBits, `TiltWideFirst,
    `TiltWideList, `TiltWideNetwork, `Toss, `TossDraw, `TossDrift,
    `TossFix, `TossMGF, `TossMoment, `TossRefresh, `TossRoot,
    `TossRootAlarm, `TossRootBook, `TossRootExact, `TossRootMoment, `TossRootPass,
    `TossRootPrefix, `TossRootTiny, `TossTails, `TowerAll, `TowerCharge,
    `TowerDigit, `TowerFactors, `TowerMeter, `TowerMod, `TowerModCost,
    `TowerModVector, `TowerProducts, `TowerQuery, `TowerSetup, `TraceArchive,
    `TraceBill, `TraceBudget, `TraceComplete, `TraceEnumerate, `TraceEstimate,
    `TraceFreeze, `TraceGains, `TraceInput, `TraceMeasure, `TraceNext,
    `TraceProbe, `TraceStored, `TraceTable, `TraceTotal, `TraceTrials,
    `TraceWork, `TransferComplete, `TrialAccept, `TrialFit, `TrialMeter,
    `TrialModulus, `TrialNat, `TrialPage, `TrialPower, `TrialPrime,
    `TrialRates, `TrialScan, `TrialStation, `UniformCost, `UniformCostRate,
    `UniformCover, `UniformEarly, `UniformEarlyField, `UniformField, `UniformGapCapacity,
    `UniformGapField, `UniformGapFit, `UniformGapOrders, `UniformGapRing, `UniformGapSigned,
    `UniformGapSource, `UniformPrice, `UniformRing, `UniformShapeAll, `UniformShapeCover,
    `UniformShapeDispatch, `UniformShapeImage, `UniformShapeInput, `UniformShapeLauncher, `UniformShapeOrder,
    `UniformShapePacked, `UniformShapeProgram, `UniformShapeReceipt, `UniformShapeRoots, `UniformShapeSigned,
    `UniformShapeTime, `UniformSigned, `UniformSwitch, `VectorBranch, `VectorBranchActual,
    `VectorBranchApply, `VectorBranchBanks, `VectorBranchBuffer, `VectorBranchDense, `VectorBranchFamily,
    `VectorBranchFork, `VectorBranchGrade, `VectorBranchLoad, `VectorBranchLocal, `VectorBranchMasked,
    `VectorBranchNode, `VectorBranchPlan, `VectorBranchPoly, `VectorBranchResidue, `VectorBranchRouting,
    `VectorBranchSparse, `VectorBranchStack, `VectorBranchTree, `VectorCost, `VectorKeys,
    `VectorPath, `VectorPower, `VectorPrefix, `VectorPrepare, `VectorRadix,
    `VectorRender, `VectorResult, `VectorSchedules, `VectorSeed, `VectorStage,
    `VectorTables, `VectorTree, `VectorWire, `WideInput, `WindowActivated,
    `WindowActual, `WindowAllocate, `WindowAppend, `WindowArrange, `WindowAssemble,
    `WindowBatch, `WindowBitPayload, `WindowBitReceipt, `WindowBits, `WindowBody,
    `WindowBook, `WindowCanonical, `WindowChannel, `WindowCoefficient, `WindowColumns,
    `WindowCombined, `WindowCompiled, `WindowDense, `WindowEncode, `WindowEncodeRows,
    `WindowExport, `WindowFamily, `WindowFile, `WindowFileBound, `WindowFileLimit,
    `WindowFlatten, `WindowFormat, `WindowFullReceipt, `WindowGrid, `WindowGroup,
    `WindowInput, `WindowInterface, `WindowJobs, `WindowJoin, `WindowLoad,
    `WindowLoader, `WindowLocal, `WindowMany, `WindowMask, `WindowMatrix,
    `WindowOpen, `WindowOrient, `WindowParallel, `WindowPlace, `WindowPlay,
    `WindowPoint, `WindowQuery, `WindowRanked, `WindowReader, `WindowReading,
    `WindowReceipt, `WindowRecipe, `WindowRecord, `WindowRecordCharge, `WindowRecordClass,
    `WindowRecordDigit, `WindowRecordFile, `WindowRecordFinal, `WindowRecordFlow, `WindowRecordMixed,
    `WindowRecordProgram, `WindowRecordRadix, `WindowRecordSite, `WindowRecordTotal, `WindowRecordWidth,
    `WindowResidue, `WindowRetain, `WindowRouting, `WindowRows, `WindowRuns,
    `WindowSearch, `WindowSelectBound, `WindowSelectNumbers, `WindowSelectPath, `WindowSelectPrice,
    `WindowSelectRead, `WindowSelectSweep, `WindowSelectTicket, `WindowSelectWidth, `WindowShort,
    `WindowSingle, `WindowSpread, `WindowStack, `WindowStages, `WindowStamped,
    `WindowState, `WindowStep, `WindowTab, `WindowTestBit, `WindowTrim,
    `WindowView, `WindowViewLimit, `WindowWire, `WindowXGroup, `WindowXRecipe,
    `WindowXRun, `WindowXSelected, `WindowXStack, `ZeroTilt, `ZeroTiltChain,
    `ZeroTiltLayout, `ZeroTiltPool
  ]
  let expectedSet := expected.foldl (fun s n => s.insert n) ({} : NameSet)
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (nm, _) in env.constants do
    if let some idx := env.getModuleIdxFor? nm then
      let mod := env.header.moduleNames[idx.toNat]!
      if expectedSet.contains mod then
        seen := seen.insert mod
        count := count+1
        for ax in ← Lean.collectAxioms nm do
          unless permitted.contains ax do
            throwError "Unexpected axiom {ax} in {nm} from {mod}"
  for mod in expected do
    unless seen.contains mod do throwError "Missing module {mod}"
  logInfo m!"{count} declarations across {seen.size} Mathlib-facing modules passed the transitive axiom audit."

  -- Check which maps are used by the proof and its definitions.
  let visit (target : Name) : Elab.Command.CommandElabM NameSet := do
    let mut todo := [target]
    let mut reached : NameSet := {}
    while !todo.isEmpty do
      let nm := todo.head!
      todo := todo.tail!
      if reached.contains nm then continue
      reached := reached.insert nm
      if let some idx := env.getModuleIdxFor? nm then
        let mod := env.header.moduleNames[idx.toNat]!
        if !(`ThinMatmul).isPrefixOf mod && !expectedSet.contains mod then continue
        if let some v := env.find? nm then
          todo := v.type.getUsedConstants.toList ++ todo
          if let some e := v.value? (allowOpaque := true) then
            todo := e.getUsedConstants.toList ++ todo
    return reached
  let reached ← visit ``ThinMatmul.fixed_width
  for nm in #[``ThinMatmul.BinarySplit.U,``ThinMatmul.BinarySplit.Q,
      ``ThinMatmul.BinarySplit.corrected,``ThinMatmul.BinarySplit.Refinement.same,
      ``ThinMatmul.BinarySplit.Refinement.triangular,``ThinMatmul.Layer.Split.input_entry,
      ``ThinMatmul.Layer.Split.output_entry] do
    unless reached.contains nm do throwError "Missing from fixed_width: {nm}"
  for nm in #[``ThinMatmul.PolynomialSplit.encode,``ThinMatmul.PolynomialSplit.decode,
      ``ThinMatmul.PolynomialSplit.four_diagonal_blocks] do
    if reached.contains nm then throwError "Old split used by fixed_width: {nm}"
  logInfo "Theorem 1.1 uses the binary split on both readers."

  -- Follow the proof terms as well as the theorem statements. This
  -- keeps the two proofs of the fixed-width result independently usable.
  let three ← visit ``ThinMatmul.BudgetTransfer.three_run_fixed
  for nm in #[``ThinMatmul.LiveCap.Inventory.replay, ``ThinMatmul.BudgetTransfer.linear_construction,
      ``ThinMatmul.BudgetTransfer.window_evaluation, ``ThinMatmul.LiveChart.Front.crossing,
      ``ThinMatmul.LiveChart.Ticket.play_step, ``ThinMatmul.LiveChart.Ticket.play_held,
      ``ThinMatmul.LiveChart.Ticket.covers, ``ThinMatmul.LiveChart.Ticket.walk,
      ``ThinMatmul.LiveChart.Front.comparison, ``ThinMatmul.BudgetTransfer.Packed.cropped_vectors,
      ``ThinMatmul.BudgetTransfer.construction_of_windows, ``ThinMatmul.BudgetTransfer.symmetric,
      ``ThinMatmul.ShortListScale.short_list, ``ThinMatmul.ShortGrouping.fixed_width] do
    unless three.contains nm do throwError "Missing from the three-run proof: {nm}"
  for nm in #[``ThinMatmul.fixed_width, ``ThinMatmul.BudgetTransfer.polynomial_construction] do
    if three.contains nm then throwError "Unexpected dependency of the three-run proof on {nm}"
  logInfo "The three-run proof uses the concrete windows and the linear grade bound."
  let thin ← visit ``ThinMatmul.Cascade.universal_thin
  for nm in #[``ThinMatmul.Cascade.below_threshold, ``ThinMatmul.BudgetTransfer.three_step_circuit,
      ``ThinMatmul.BudgetTransfer.integral_lists, ``ThinMatmul.LiveChart.Front.crossing,
      ``ThinMatmul.Straight.plug_spec, ``ThinMatmul.Straight.panelCode_spec,
      ``ThinMatmul.BudgetTransfer.three_step_script, ``ThinMatmul.Straight.combineCode_spec,
      ``ThinMatmul.SmoothOrders.order_code, ``ThinMatmul.BatchBuilder.plainMap_spec,
      ``ThinMatmul.Addressed.first, ``ThinMatmul.PlainPacket.Computed.construct,
      ``ThinMatmul.Straight.Batched.build_spec, ``ThinMatmul.Straight.Bilinear.reorient_spec,
      ``ThinMatmul.Straight.Bilinear.universal] do
    unless thin.contains nm do throwError "Missing from the quantitative thin circuit proof: {nm}"
  logInfo "The quantitative bound uses routed lists, substitution and universal evaluation."
  let fourier ← visit ``ThinMatmul.SmoothOrders.common_fourier_orders
  for nm in #[``ThinMatmul.SmoothOrders.reserve_digits, ``ThinMatmul.SmoothOrders.trace_lengths,
      ``ThinMatmul.IntegralAlgebra.specialization, ``ThinMatmul.IntegralAlgebra.cyclic_height,
      ``ThinMatmul.SmoothOrders.free_coordinates, ``ThinMatmul.IntegralAlgebra.rank_bound,
      ``ThinMatmul.IntegralAlgebra.digits_spec,
      ``ThinMatmul.Fourier.composite, ``ThinMatmul.IntegralAlgebra.clear] do
    unless fourier.contains nm do throwError "Missing from the common Fourier orders proof: {nm}"
  let prefixProof ← visit ``ThinMatmul.IntegralAlgebra.prefix_scaling
  for nm in #[``ThinMatmul.IntegralAlgebra.cyclic_height, ``ThinMatmul.IntegralAlgebra.prefix_bits,
      ``ThinMatmul.IntegralAlgebra.path_bits, ``ThinMatmul.IntegralAlgebra.scale_fixed] do
    unless prefixProof.contains nm do throwError "Missing from the Fourier prefix proof: {nm}"
  logInfo "The Fourier lemma uses one family of orders and bounds both cyclic prefixes and integer scaling."
  let fixedShapes ← visit ``ThinMatmul.Aspect.fixed_shapes
  let allShapes ← visit ``ThinMatmul.Aspect.growing_shapes
  unless fixedShapes.contains ``ThinMatmul.Aspect.AnyShape.fixed do
    throwError "The fixed-shape theorem lost its fixed-exponent estimate"
  for nm in #[``ThinMatmul.Aspect.all_dimensions, ``ThinMatmul.Aspect.Scale.itinerary, ``ThinMatmul.Aspect.Scale.Itinerary.independent,
      ``ThinMatmul.Aspect.Scale.roots, ``ThinMatmul.Aspect.Scale.total_work,
      ``ThinMatmul.Aspect.Family.step, ``ThinMatmul.Straight.simultaneousCode_spec] do
    unless fixedShapes.contains nm && allShapes.contains nm do
      throwError "Missing from the common shape construction at {nm}"
  logInfo "The fixed-shape theorem and the companion use the same itinerary and mixed Fourier layers."
  let packed ← visit ``ThinMatmul.WordRAM.ring_deadline
  for nm in #[``ThinMatmul.WordRAM.generate_ok, ``ThinMatmul.WordRAM.from_root,
      ``ThinMatmul.WordRAM.thin_factors, ``ThinMatmul.BudgetTransfer.three_step_circuit] do
    unless packed.contains nm do throwError "Missing from the packed evaluation proof: {nm}"
  logInfo "The packed execution bound uses a root program from the quantitative construction."
  for target in #[``ThinMatmul.WordRAM.script_times, ``ThinMatmul.WordRAM.Last.script_times] do
    let compiled ← visit target
    for nm in #[``ThinMatmul.WordRAM.fixed_supplier, ``ThinMatmul.WordRAM.Supplier.offer,
        ``ThinMatmul.Cascade.Compile.machines, ``ThinMatmul.Cascade.Compile.carry,
        ``ThinMatmul.Cascade.step_with, ``ThinMatmul.BudgetTransfer.Flat.Book.build,
        ``ThinMatmul.BudgetTransfer.Flat.Data.sourceCode, ``ThinMatmul.BudgetTransfer.Flat.flatten_valid, ``ThinMatmul.Straight.plug_spec] do
      unless compiled.contains nm do throwError "Missing {nm} from {target}"
    if compiled.contains ``ThinMatmul.WordRAM.generate_ok then
      throwError "The table compiler unexpectedly used exhaustive gate search."
  logInfo "Both packed layouts use the fixed table, powered seeds and the computed batches."
  for target in #[``ThinMatmul.WordRAM.charged_times, ``ThinMatmul.WordRAM.both_charged] do
    let metered ← visit target
    for nm in #[``ThinMatmul.WordRAM.stable_orders, ``ThinMatmul.WordRAM.Supplier.registered,
        ``ThinMatmul.Cascade.Compile.Machine.frozen_eq, ``ThinMatmul.Cascade.Compile.Machine.measured_total,
        ``ThinMatmul.Cascade.Compile.Machine.lookup_poly, ``ThinMatmul.Cascade.Compile.Machine.debits_poly,
        ``ThinMatmul.WordRAM.Flat.Archive.physical_bound, ``ThinMatmul.WordRAM.Backend.Invoice.debit, ``ThinMatmul.BudgetTransfer.Flat.Book.visits] do
      unless metered.contains nm do throwError "Missing {nm} from {target}"
    if metered.contains ``ThinMatmul.WordRAM.generate_ok then
      throwError "The metered proof used exhaustive gate search."
  logInfo "The setup charges are paid by the same supplier that serves the packed requests."
  let generated ← visit ``ThinMatmul.Cascade.Compile.Guarded.generated_search
  for nm in #[``ThinMatmul.Cascade.Compile.Guarded.from_dimensions,
      ``ThinMatmul.Cascade.Compile.Guarded.Scales.run_eq,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.archive,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.batch_eq,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.pathBill_bound,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.receipt,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.bitReceipt,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.kits,
      ``ThinMatmul.BudgetTransfer.Flat.primeCost_poly,
      ``ThinMatmul.Cascade.Compile.Guarded.seeded_bits] do
    unless generated.contains nm do throwError "Generated search did not use {nm}"
  logInfo "Generated search uses the order sweep, routing ledger and signed prime-local tables."

  let together ← visit ``ThinMatmul.Cascade.Compile.Guarded.generated_clock
  for nm in #[``ThinMatmul.BudgetTransfer.Flat.Paid.rowSetup,
      ``ThinMatmul.ChainRows.Prefix.Outer.actual,
      ``ThinMatmul.ChainRows.Prefix.Outer.bill_table,
      ``ThinMatmul.ChainRows.Prefix.Outer.licensed,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.crtBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.transport_page,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.source_page,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.rowBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.chartBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.shortBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.wires_page,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.rootCharge_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.records_page,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.columnBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.addressBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.xFrameBill_le,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.fullReceipt,
      ``ThinMatmul.Cascade.Compile.Guarded.Scales.extra_bound,
      ``ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.initial_ok,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.vectorBill_le,
      ``ThinMatmul.IntegralAlgebra.Recover.Radix.issued,
      ``ThinMatmul.LiveCap.Inventory.Meter.choose_paid,
      ``ThinMatmul.IntegralAlgebra.Recover.Radix.write_exact,
      ``ThinMatmul.IntegralAlgebra.Digits.setup,
      ``ThinMatmul.Cascade.Compile.Guarded.Scales.correct,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.tight_eq,
      ``ThinMatmul.BudgetTransfer.Flat.render_seed,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.bitReceipt,
      ``ThinMatmul.BudgetTransfer.Flat.Data.receipt,
      ``ThinMatmul.BudgetTransfer.Flat.Data.firstSupply,
      ``ThinMatmul.BudgetTransfer.Flat.Data.vectorSupply] do
    unless together.contains nm do throwError "Missing combined charge or catalog identity at {nm}"
  logInfo "The generated table agrees with the charged catalog. The cost includes selector visits, signed vector files, primary X frames, initial and column grades, layout instructions, serialization and all three operand generators."

  let ranked ← visit ``ThinMatmul.WordRAM.ranked_thin
  for nm in #[``ThinMatmul.WordRAM.paired_gap, ``ThinMatmul.Cascade.Compile.Guarded.generated_clock,
      ``ThinMatmul.WordRAM.ThinRank.fits, ``ThinMatmul.WordRAM.ThinRank.covers,
      ``ThinMatmul.WordRAM.IntegerSource.ranked, ``ThinMatmul.WordRAM.Graded.searchFee_eq,
      ``ThinMatmul.Straight.Bilinear.universal, ``ThinMatmul.WordRAM.Offer.counts] do
    unless ranked.contains nm do throwError "Missing ranked generation at {nm}"
  logInfo "One generated script meets the work and product bounds for every admissible width."
  let packedRing ← visit ``ThinMatmul.WordRAM.Uniform.ring
  let packedSigned ← visit ``ThinMatmul.WordRAM.Uniform.signed
  for nm in #[``ThinMatmul.Aspect.Mesh.Transition.Proof.stamp, ``ThinMatmul.Aspect.Mesh.Transition.launch_ok,
      ``ThinMatmul.WordRAM.Uniform.switch_bound, ``ThinMatmul.WordRAM.Uniform.large,
      ``ThinMatmul.WordRAM.Uniform.small, ``ThinMatmul.Aspect.Mesh.Transition.roots,
      ``ThinMatmul.Aspect.Mesh.Transition.root_side, ``ThinMatmul.Aspect.Mesh.billing,
      ``ThinMatmul.Cascade.Compile.Guarded.generated_clock] do
    unless packedRing.contains nm && packedSigned.contains nm do throwError "Missing common uniformity proof at {nm}"
  unless packedRing.contains ``ThinMatmul.WordRAM.uniform_ring &&
      packedRing.contains ``ThinMatmul.Aspect.Mesh.Transition.ring_program &&
      packedSigned.contains ``ThinMatmul.WordRAM.uniform_signed &&
      packedSigned.contains ``ThinMatmul.Aspect.Mesh.Transition.signed_program &&
      packedSigned.contains ``ThinMatmul.PackedRam.Integer.recover do throwError "Missing algorithm in a uniform clock"
  logInfo "The ring and integer clocks have the same two regimes, including the signed conversion."
  let fastInput ← visit ``ThinMatmul.WordRAM.Input.optimal
  unless fastInput.contains ``ThinMatmul.WordRAM.Input.last_lower &&
      fastInput.contains ``ThinMatmul.WordRAM.both_charged do throwError "Missing a direction of packed optimality"
  let allGaps ← visit ``ThinMatmul.WordRAM.Uniform.field
  for nm in #[``ThinMatmul.WordRAM.uniform_field, ``ThinMatmul.WordRAM.Uniform.transition_rate,
      ``ThinMatmul.WordRAM.Uniform.switch_bound, ``ThinMatmul.WordRAM.Uniform.large,
      ``ThinMatmul.WordRAM.Uniform.small, ``ThinMatmul.WordRAM.Uniform.early_field, ``ThinMatmul.Aspect.Mesh.Field.Run.program,
      ``ThinMatmul.Aspect.Mesh.Transition.roots, ``ThinMatmul.Aspect.Mesh.Transition.root_side,
      ``ThinMatmul.Aspect.Mesh.Field.execute, ``ThinMatmul.Cascade.Compile.Guarded.generated_clock] do
    unless allGaps.contains nm do throwError "The uniform field clock dropped {nm}"
  logInfo "The gap-independent starting size pays for the bit comparison, the integer roots and both field algorithms."
  let pricedField ← visit ``ThinMatmul.Aspect.Mesh.Field.generated
  for nm in #[``ThinMatmul.Aspect.Mesh.Transition.Proof.started, ``ThinMatmul.Aspect.Mesh.Transition.launch_ok,
      ``ThinMatmul.Aspect.Mesh.Field.integer_cut, ``ThinMatmul.Aspect.Mesh.Field.available, ``ThinMatmul.Aspect.Mesh.Field.execute,
      ``ThinMatmul.WordRAM.Monic.field_result, ``ThinMatmul.WordRAM.Monic.prepare_bound,
      ``ThinMatmul.Aspect.Mesh.billing, ``ThinMatmul.Aspect.Mesh.scan_bound] do
    unless pricedField.contains nm do throwError "Missing field charge at {nm}"
  let issued ← visit ``ThinMatmul.WordRAM.issued_thin
  for nm in #[``ThinMatmul.WordRAM.IntegerSource.paid, ``ThinMatmul.WordRAM.IntegerSource.restore,
      ``ThinMatmul.WordRAM.paired_gap, ``ThinMatmul.WordRAM.Named.polynomial,
      ``ThinMatmul.Straight.Bilinear.universal, ``ThinMatmul.WordRAM.Offer.counts] do
    unless issued.contains nm do throwError "Missing rank or delivery proof at {nm}"
  logInfo "The charged rank-constrained program includes the crop, transposition, tape and readback."
  let reads ← visit ``ThinMatmul.WordRAM.Input.last_lower
  for nm in #[``ThinMatmul.WordRAM.Input.changes, ``ThinMatmul.WordRAM.Input.flag_flip,
      ``ThinMatmul.WordRAM.Input.binary_injective] do
    unless reads.contains nm do throwError "Missing encoded packed input bound at {nm}"
  logInfo "The lower bound for reading the first input uses valid individual bit flips and the polynomial-basis output."
  let paidShapes ← visit ``ThinMatmul.Aspect.Mesh.clock
  for nm in #[``ThinMatmul.Aspect.Mesh.billing, ``ThinMatmul.Aspect.Mesh.generated,
      ``ThinMatmul.Aspect.Mesh.encodable, ``ThinMatmul.Aspect.Mesh.supply,
      ``ThinMatmul.Aspect.Splits.Mesh.approximate, ``ThinMatmul.Aspect.Splits.Mesh.emit,
      ``ThinMatmul.Aspect.Mesh.Script.fee_eleven, ``ThinMatmul.Aspect.Mesh.scan_bound,
      ``ThinMatmul.WordRAM.WideRun.meter, ``ThinMatmul.Aspect.Mesh.charge_bound,
      ``ThinMatmul.Aspect.Scale.Engine.circuit_spec, ``ThinMatmul.Aspect.Mesh.integer_sides,
      ``ThinMatmul.Aspect.Mesh.Trace.charge_poly] do
    unless paidShapes.contains nm do throwError "Missing charges or script production at {nm}"
  logInfo "General shapes pay for integer rounding, the bounded search, every parsed record, the selected program and all wire queries."
  let fixedThin ← visit ``ThinMatmul.WordRAM.Fixed.thin
  let fixedWide ← visit ``ThinMatmul.WordRAM.Fixed.columns
  unless fixedThin.contains ``ThinMatmul.WordRAM.both_charged &&
      fixedWide.contains ``ThinMatmul.Aspect.Mesh.columns do throwError "Missing a clock in fixed-point multiplication"
  for nm in #[``ThinMatmul.WordRAM.Fixed.combine, ``ThinMatmul.WordRAM.Fixed.precision,
      ``ThinMatmul.WordRAM.Fixed.components, ``ThinMatmul.PackedRam.Integer.recover,
      ``ThinMatmul.WordRAM.Signed.residue] do
    unless fixedThin.contains nm && fixedWide.contains nm do throwError "Missing fixed-point proof at {nm}"
  logInfo "Both fixed-point algorithms use the modular passes, exact centering and additive binary scales."
  let highBorder ← visit ``ThinMatmul.Border.columns_ceil
  unless highBorder.contains ``ThinMatmul.Border.cyclic &&
      highBorder.contains ``ThinMatmul.Border.all_shapes do throwError "Missing permutation or full rank theorem for the column specialization"
  let lowBorder ← visit ``ThinMatmul.Border.Grow.border_floor_bound
  unless lowBorder.contains ``ThinMatmul.Border.Grow.border_square do throwError "Missing square threshold rank bound"
  logInfo "The column rank estimates cover every width, including a largest third dimension."
  let generalRank ← visit ``ThinMatmul.Border.all_shapes
  for nm in #[``ThinMatmul.Border.Refresh.global_mass, ``ThinMatmul.Border.Refresh.occupy,
      ``ThinMatmul.Border.Refresh.by_codes, ``ThinMatmul.Border.Global.border_rank,
      ``ThinMatmul.Border.March.pass, ``ThinMatmul.Border.Series.interval] do
    unless generalRank.contains nm do throwError "Missing finite gain or transfer proof at {nm}"
  logInfo "The all-shapes rank bound uses the finite gain law and the interval restrictions."
  let pairedProof ← visit ``ThinMatmul.Border.Tail.paired_gains
  for nm in #[``ThinMatmul.Border.Tail.indexed, ``ThinMatmul.Border.Tail.Chosen.precise,
      ``ThinMatmul.Border.Tail.expectation, ``ThinMatmul.Border.Tail.variance,
      ``ThinMatmul.Border.Tail.Chosen.batch, ``ThinMatmul.TiltGains.simulate] do
    unless pairedProof.contains nm do throwError "Missing common second moves or score estimate at {nm}"
  logInfo "One schedule gives the sharp mean, variance and rounded batch estimates."
  let packedProof ← visit ``ThinMatmul.RunLoans.packing_batches
  for nm in #[``ThinMatmul.RunLoans.choose_traces, ``ThinMatmul.RunLoans.tilt_area,
      ``ThinMatmul.BudgetTransfer.Packed.lower_core, ``ThinMatmul.LiveCap.live_path] do
    unless packedProof.contains nm do throwError "Missing batch dimensions or area bound at {nm}"
  let scans ← visit ``ThinMatmul.SharedScan.general
  for nm in #[``ThinMatmul.SharedScan.mass_count, ``ThinMatmul.SharedScan.partial_step,
      ``ThinMatmul.SharedScan.weighted_geo, ``ThinMatmul.SharedScan.start_cost_keys,
      ``ThinMatmul.SharedScan.enough_starts, ``ThinMatmul.RecursivePacket.real_packets,
      ``ThinMatmul.SharedScan.encode_coeff, ``ThinMatmul.SharedScan.batch_read,
      ``ThinMatmul.SharedScan.layer_work, ``ThinMatmul.SharedScan.tensor_degree] do
    unless scans.contains nm do throwError "Missing shared scan argument {nm}"
  for (top,step) in #[(``ThinMatmul.SharedScan.shared_layer, ``ThinMatmul.SharedScan.key_input),
      (``ThinMatmul.SharedScan.scan_degree, ``ThinMatmul.SharedScan.layer_degree),
      (``ThinMatmul.SharedScan.scan_coeff, ``ThinMatmul.SharedScan.layer_coeff)] do
    unless (← visit top).contains step do throwError "Missing scan implementation {step}"
  logInfo "Lemma A.1 checks different factors, general mass ratios and polynomial coefficients."
  let interpolation ← visit ``ThinMatmul.BudgetTransfer.Packed.distinct_points
  for nm in #[``ThinMatmul.PackedFourier.Chain.interpolate, ``ThinMatmul.PackedReserve.fixed] do
    unless interpolation.contains nm do throwError "Missing arbitrary interpolation step: {nm}"
  logInfo "The packing lemma composes all groups for arbitrary distinct interpolation points."
  let allScales ← visit ``ThinMatmul.Cascade.combining_copies
  for nm in #[``ThinMatmul.BudgetTransfer.three_step_circuit, ``ThinMatmul.Straight.vector,
      ``ThinMatmul.BudgetTransfer.integral_lists] do
    unless allScales.contains nm do throwError "Missing finite range or integral lists at {nm}"
  logInfo "The transfer includes the initial range from two and both sides of the area estimate are checked."
  let cutoffProof ← visit ``ThinMatmul.Cascade.below_cutoff
  for nm in #[``ThinMatmul.Cascade.below_threshold, ``ThinMatmul.Cascade.product_cutoff] do
    unless cutoffProof.contains nm do throwError "Missing product cutoff or original circuit at {nm}"
  let inputMap ← visit ``ThinMatmul.BudgetTransfer.first_input_map
  for nm in #[``ThinMatmul.RunLoans.packing_batches, ``ThinMatmul.BudgetTransfer.orders_fit, ``ThinMatmul.BudgetTransfer.routed_map,
      ``ThinMatmul.BudgetTransfer.reserved_choice, ``ThinMatmul.BudgetTransfer.Packed.seed_power,
      ``ThinMatmul.BudgetTransfer.Packed.Loaders.readers_power,
      ``ThinMatmul.BudgetTransfer.Packed.window_power, ``ThinMatmul.BudgetTransfer.Packed.chain_power] do
    unless inputMap.contains nm do throwError "Missing common restrictions or polynomial exponent at {nm}"
  logInfo "The first input map fixes the dimensions before the prime and bounds the exponent of the common order."
  let sharpBorder ← visit ``ThinMatmul.Border.Grow.border_threshold
  let sharpSquare ← visit ``ThinMatmul.Border.Grow.border_square
  for nm in #[``ThinMatmul.Border.Grow.supply, ``ThinMatmul.Border.Grow.extra_width, ``ThinMatmul.Border.Grow.induct,
      ``ThinMatmul.Border.Grow.schedule, ``ThinMatmul.Border.Grow.setup,
      ``ThinMatmul.Border.Grow.pay_size, ``ThinMatmul.Border.Grow.advance,
      ``ThinMatmul.Border.Grow.reward, ``ThinMatmul.Border.Grow.pay,
      ``ThinMatmul.Border.Grow.finish, ``ThinMatmul.Border.Tail.Toss.Root.exact_reward,
      ``ThinMatmul.Border.Tail.Toss.Root.failure,
      ``ThinMatmul.Border.Occupancy.multi_lower] do
    unless sharpBorder.contains nm && sharpSquare.contains nm do
      throwError "Missing a step of the adaptive threshold bound at {nm}"
  logInfo "Both threshold bounds with leading constant two use adaptive root selection, the occupation law and row accounting."
  let below ← visit ``ThinMatmul.Border.Grow.deficit_width
  let power ← visit ``ThinMatmul.Border.Grow.power_deficit
  for nm in #[``ThinMatmul.Border.Grow.supply, ``ThinMatmul.Border.Grow.Window.deficit,
      ``ThinMatmul.Border.Occupancy.multi_tail, ``ThinMatmul.Border.Tail.Toss.Root.failure] do
    unless below.contains nm && power.contains nm do
      throwError "Missing a dependency of the width deficit estimates at {nm}"
  logInfo "The two deficit estimates use the same recursion and the restarted occupation tail."
  let coefficients ← visit ``ThinMatmul.WordRAM.ResidueLayout.d_one
  for nm in #[``ThinMatmul.WordRAM.ResidueLayout.room, ``ThinMatmul.WordRAM.ResidueLayout.coefficient_time,
      ``ThinMatmul.WordRAM.both_charged, ``ThinMatmul.WordRAM.ResidueLayout.account,
      ``ThinMatmul.WordRAM.ResidueLayout.pack_slots, ``ThinMatmul.WordRAM.ResidueLayout.read_slots] do
    unless coefficients.contains nm do throwError "Missing conversion or packed time bound at {nm}"
  logInfo "The coefficient layout uses the packed algorithm and charges both conversions."
  let boundaryClock ← visit ``ThinMatmul.Cascade.Compile.Guarded.First.boundary_clock
  for nm in #[``ThinMatmul.Cascade.Compile.Guarded.First.Engine.build,
      ``ThinMatmul.Cascade.Compile.Guarded.First.Engine.seedBuild_eq,
      ``ThinMatmul.Cascade.Compile.Guarded.First.source_controlled,
      ``ThinMatmul.BudgetTransfer.Flat.Tilt.Paid.directBezout_le,
      ``ThinMatmul.BudgetTransfer.Flat.Tilt.Paid.directExtraCost_le,
      ``ThinMatmul.BudgetTransfer.Flat.Tilt.Paid.directCost_le,
      ``ThinMatmul.Cascade.Compile.Guarded.First.policyCharge_controlled,
      ``ThinMatmul.Cascade.Compile.Guarded.First.Stations.secure,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.packed_reader,
      ``ThinMatmul.WordRAM.WideRun.meter, ``ThinMatmul.WordRAM.wide_run] do
    unless boundaryClock.contains nm do throwError "Missing generation or charge at {nm}"
  logInfo "Boundary cost includes both prime readers, the three stations, discarded trials and wire queries."
  let integerClock ← visit ``ThinMatmul.WordRAM.generated_clock
  for nm in #[``ThinMatmul.WordRAM.IntegerSource.generate, ``ThinMatmul.WordRAM.Graded.fee_eq,
      ``ThinMatmul.WordRAM.Graded.generate_eq, ``ThinMatmul.Cascade.Compile.Guarded.Origin.production,
      ``ThinMatmul.Cascade.Compile.Guarded.Scales.bill, ``ThinMatmul.Cascade.Compile.Guarded.Scales.extra,
      ``ThinMatmul.Cascade.Compile.Guarded.Scales.search, ``ThinMatmul.WordRAM.graded_clock] do
    unless integerClock.contains nm do throwError "Missing charged generation at {nm}"
  logInfo "The packed supplier keeps the price of regeneration and works from five integer parameters."
  let graded ← visit ``ThinMatmul.WordRAM.graded_clock
  for nm in #[``ThinMatmul.BudgetTransfer.Flat.Data.receipt,
      ``ThinMatmul.BudgetTransfer.Flat.Data.operands,
      ``ThinMatmul.BudgetTransfer.Flat.Data.firstSupply,
      ``ThinMatmul.BudgetTransfer.Flat.Data.vectorSupply,
      ``ThinMatmul.RawPort.Repair.paidDecoder,
      ``ThinMatmul.RawPort.firstPlus,
      ``ThinMatmul.RawPort.packet,
      ``ThinMatmul.Cascade.Compile.Guarded.generated_clock,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.tight_eq,
      ``ThinMatmul.BudgetTransfer.Flat.Paid.bitReceipt] do
    unless graded.contains nm do throwError "Missing operand generation in the guarded clock at {nm}"
  logInfo "The guarded clock uses generated catalogs and all three operand generators."
  for nm in #[``ThinMatmul.BudgetTransfer.Flat.Stored.restore,
      ``ThinMatmul.WordRAM.Literal.pull_eq,
      ``ThinMatmul.WordRAM.Literal.slice_eq,
      ``ThinMatmul.WordRAM.Literal.recover,
      ``ThinMatmul.WordRAM.Literal.loaded,
      ``ThinMatmul.WordRAM.stored_clock,
      ``ThinMatmul.WordRAM.Literal.load,
      ``ThinMatmul.BudgetTransfer.Flat.Stored.readImage] do
    unless graded.contains nm do throwError "The packed clock bypasses {nm}"
  logInfo "One fixed binary string supplies the three tables at every size."
  for nm in #[``ThinMatmul.Cascade.Compile.Guarded.uniform_search, ``ThinMatmul.Cascade.Compile.Guarded.shared_run,
      ``ThinMatmul.Cascade.Compile.Guarded.shared_count, ``ThinMatmul.BudgetTransfer.GradeLaw.denominator,
      ``ThinMatmul.BudgetTransfer.Flat.Data.live_paths, ``ThinMatmul.BudgetTransfer.Flat.Book.uniform_debit,
      ``ThinMatmul.BudgetTransfer.Flat.Book.charged, ``ThinMatmul.BudgetTransfer.Flat.Data.compact_valid,
      ``ThinMatmul.BudgetTransfer.Flat.short_row, ``ThinMatmul.BudgetTransfer.Flat.Data.rawNames,
      ``ThinMatmul.BudgetTransfer.Flat.Data.rendered, ``ThinMatmul.BudgetTransfer.postPrice_bound,
      ``ThinMatmul.BudgetTransfer.wiring_pass, ``ThinMatmul.BudgetTransfer.Flat.Entry.scanReceipt,
      ``ThinMatmul.WordRAM.Flat.Freeze.fee_le, ``ThinMatmul.WordRAM.half_bill] do
    unless graded.contains nm do throwError "Missing {nm} in the gap-dependent clock"
  if graded.contains ``ThinMatmul.WordRAM.generate_ok then
    throwError "The quantitative clock used exhaustive gate search."
  logInfo "One tensor power pays for the measured passes at every gap."
  for target in #[``ThinMatmul.WordRAM.time_uniform, ``ThinMatmul.WordRAM.time_sharp,
      ``ThinMatmul.WordRAM.time_curved] do
    let wide ← visit target
    for nm in #[``ThinMatmul.WordRAM.wide_run, ``ThinMatmul.WordRAM.Named.loaded,
        ``ThinMatmul.WordRAM.Named.polynomial, ``ThinMatmul.WordRAM.power_cost] do
      unless wide.contains nm do throwError "Missing {nm} in {target}"
    if wide.contains ``ThinMatmul.WordRAM.generate_ok then
      throwError "The general shape proof used exhaustive gate search."
  logInfo "The boundary and rectangular proofs compile the arithmetic witness directly."
  let seeded ← visit ``ThinMatmul.Cascade.Compile.Guarded.seeded
  for nm in #[``ThinMatmul.BudgetTransfer.Flat.prepare, ``ThinMatmul.Cascade.Compile.Guarded.order_degree,
      ``ThinMatmul.Cascade.Compile.Guarded.Material.go] do
    unless seeded.contains nm do throwError "Seed replay missing {nm}"
  logInfo "Integer headers and per-prime tables suffice for the guarded replay."

#print axioms ThinMatmul.fixed_width
#print axioms ThinMatmul.square_rank_lower
#print axioms ThinMatmul.Shape.square
#print axioms ThinMatmul.SmoothOrders.field_transforms
#print axioms ThinMatmul.Panel.narrow_panels
#print axioms ThinMatmul.SmoothOrders.common_reservations
#print axioms ThinMatmul.IntegralCombine.merge
#print axioms ThinMatmul.MarkedRows.single_and_shared
#print axioms ThinMatmul.SharedScan.general
#print axioms ThinMatmul.SharedScan.shared_layer
#print axioms ThinMatmul.SharedScan.scan_degree
#print axioms ThinMatmul.SharedScan.scan_coeff
#print axioms ThinMatmul.WeightedScan.real_scores
#print axioms ThinMatmul.RecursivePacket.real_packets
#print axioms ThinMatmul.ReaderPolicy.DyadicBlock.Budget.reader_block
#print axioms ThinMatmul.ReaderPolicy.DyadicBlock.Budget.changing_windows
#print axioms ThinMatmul.ActualGains.three
#print axioms ThinMatmul.BudgetTransfer.three_runs
#print axioms ThinMatmul.BudgetTransfer.construction_of_readers
#print axioms ThinMatmul.BudgetTransfer.Packed.order_loss
#print axioms ThinMatmul.IntegralAlgebra.Initial.initial_bounds
#print axioms ThinMatmul.IntegralAlgebra.Prepared.spare_left
#print axioms ThinMatmul.IntegralAlgebra.BodyColumns.actual
#print axioms ThinMatmul.BudgetTransfer.construction_of_groups
#print axioms ThinMatmul.BudgetTransfer.polynomial_construction
#print axioms ThinMatmul.BudgetTransfer.Packed.graded_ready
#print axioms ThinMatmul.IntegralAlgebra.VectorBranch.gradedX
#print axioms ThinMatmul.BudgetTransfer.construction_of_matrix
#print axioms ThinMatmul.BudgetTransfer.construction_of_wide
#print axioms ThinMatmul.ChainRows.Prefix.within
#print axioms ThinMatmul.ChainRows.Prefix.Machine.parallel
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Passive.grades
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Edge.split_bits
#print axioms ThinMatmul.ChainRows.Prefix.Machine.bit_limit
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Space.Model.parallel
#print axioms ThinMatmul.BudgetTransfer.construction_of_windows
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight.ordinary
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight.exchange
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Live.unit
#print axioms ThinMatmul.ChainRows.Prefix.Parallel.pad
#print axioms ThinMatmul.PackedBranch.Plan.pool_on
#print axioms ThinMatmul.PackedBranch.Plan.pool_off
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Space.Retained.parallel
#print axioms ThinMatmul.LiveCap.timing
#print axioms ThinMatmul.LiveCap.timed_site
#print axioms ThinMatmul.LiveCap.Marked.clock
#print axioms ThinMatmul.LiveCap.Marked.itinerary
#print axioms ThinMatmul.LiveCap.Site.capacity
#print axioms ThinMatmul.LiveCap.Site.room
#print axioms ThinMatmul.LiveCap.Site.width
#print axioms ThinMatmul.LiveChart.extend
#print axioms ThinMatmul.LiveChart.center_box
#print axioms ThinMatmul.LiveChart.law
#print axioms ThinMatmul.LiveChart.part
#print axioms ThinMatmul.LiveChart.model
#print axioms ThinMatmul.PackedBranch.Parallel.Flow.compile
#print axioms ThinMatmul.PackedBranch.Parallel.Flow.reader_block
#print axioms ThinMatmul.IntegralAlgebra.VectorBranch.Routed.Basic.heights
#print axioms ThinMatmul.IntegralAlgebra.VectorBranch.Routed.sizePrice
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Edge.SplitHeight.selected
#print axioms ThinMatmul.ReaderResidue.Safe.first_all
#print axioms ThinMatmul.ReaderResidue.Safe.second_all
#print axioms ThinMatmul.ReaderResidue.Safe.released
#print axioms ThinMatmul.BudgetTransfer.Packed.routed_vectors
#print axioms ThinMatmul.LiveChart.evaluate
#print axioms ThinMatmul.LiveChart.construction
#print axioms ThinMatmul.PackedBranch.Parallel.Flow.Simulates.read
#print axioms ThinMatmul.PackedBranch.Parallel.Flow.widen_off
#print axioms ThinMatmul.BudgetTransfer.Packed.cropped_vectors
#print axioms ThinMatmul.LiveCap.Inventory.after_eq
#print axioms ThinMatmul.RunClock.Config.profile_split
#print axioms ThinMatmul.LiveChart.Cut.order
#print axioms ThinMatmul.LiveChart.Cut.independent
#print axioms ThinMatmul.LiveChart.Placement.address
#print axioms ThinMatmul.LiveChart.Placement.recognized
#print axioms ThinMatmul.LiveChart.Placement.sufficient
#print axioms ThinMatmul.LiveChart.chronological
#print axioms ThinMatmul.LiveChart.total
#print axioms ThinMatmul.LiveChart.track_injective
#print axioms ThinMatmul.LiveChart.track_prior
#print axioms ThinMatmul.LiveChart.book
#print axioms ThinMatmul.LiveChart.Book.reads
#print axioms ThinMatmul.LiveChart.ribbon_at
#print axioms ThinMatmul.LiveChart.initial
#print axioms ThinMatmul.LiveChart.Cut.assign
#print axioms ThinMatmul.LiveChart.Ticket.send
#print axioms ThinMatmul.LiveChart.Ticket.grid_fits
#print axioms ThinMatmul.LiveCap.Inventory.mapped
#print axioms ThinMatmul.LiveCap.Inventory.Sweep.expose
#print axioms ThinMatmul.LiveCap.Inventory.stepX
#print axioms ThinMatmul.LiveCap.Inventory.completeY
#print axioms ThinMatmul.LiveCap.Inventory.completeZ
#print axioms ThinMatmul.LiveChart.prefix_clock
#print axioms ThinMatmul.LiveChart.original
#print axioms ThinMatmul.ReaderPolicy.Setup.layers
#print axioms ThinMatmul.ReaderPolicy.Setup.valid_layers
#print axioms ThinMatmul.LiveChart.lift_apply
#print axioms ThinMatmul.LiveChart.compiled
#print axioms ThinMatmul.LiveChart.operator_entry
#print axioms ThinMatmul.LiveChart.operator_off
#print axioms ThinMatmul.LiveChart.Front.turn
#print axioms ThinMatmul.LiveChart.Front.begin_ready
#print axioms ThinMatmul.LiveChart.Front.Position.advance
#print axioms ThinMatmul.LiveChart.Front.Row.separate_child
#print axioms ThinMatmul.LiveChart.Front.Row.aligned
#print axioms ThinMatmul.LiveChart.Front.Row.execute_all
#print axioms ThinMatmul.LiveChart.Front.comparison
#print axioms ThinMatmul.LiveChart.Front.construction_of_crossing
#print axioms ThinMatmul.LiveChart.Ticket.walk
#print axioms ThinMatmul.LiveChart.Ticket.at_exists
#print axioms ThinMatmul.LiveChart.Ticket.at_unique
#print axioms ThinMatmul.LiveChart.Ticket.open_spots
#print axioms ThinMatmul.LiveChart.Ticket.close_spots
#print axioms ThinMatmul.LiveChart.Ticket.play_held
#print axioms ThinMatmul.LiveChart.Ticket.covers
#print axioms ThinMatmul.LiveChart.Front.pass_window
#print axioms ThinMatmul.LiveCap.Inventory.Mapped.path_at
#print axioms ThinMatmul.LiveChart.Ticket.same_residue
#print axioms ThinMatmul.LiveCap.Inventory.Inside.measured
#print axioms ThinMatmul.LiveChart.Ticket.tickY
#print axioms ThinMatmul.LiveChart.Ticket.tickZ
#print axioms ThinMatmul.LiveChart.Ticket.play_step
#print axioms ThinMatmul.LiveChart.Ticket.apply_single
#print axioms ThinMatmul.LiveChart.Front.crossing
#print axioms ThinMatmul.LiveChart.Front.routed
#print axioms ThinMatmul.BudgetTransfer.window_evaluation
#print axioms ThinMatmul.BudgetTransfer.linear_construction
#print axioms ThinMatmul.BudgetTransfer.symmetric_list
#print axioms ThinMatmul.BudgetTransfer.linear_budgets
#print axioms ThinMatmul.BudgetTransfer.three_run_short
#print axioms ThinMatmul.BudgetTransfer.three_run_fixed
#print axioms ThinMatmul.TiltGains.scored
#print axioms ThinMatmul.ZeroTilt.tilt_debt_bound
#print axioms ThinMatmul.RunLoans.tilt_area
#print axioms ThinMatmul.RunLoans.choose_traces
#print axioms ThinMatmul.BudgetTransfer.build_adaptive
#print axioms ThinMatmul.BudgetTransfer.integral_lists
#print axioms ThinMatmul.Straight.combine
#print axioms ThinMatmul.Straight.Bilinear.universal
#print axioms ThinMatmul.Cascade.transfer
#print axioms ThinMatmul.BudgetTransfer.three_step_circuit
#print axioms ThinMatmul.WordRAM.packed
#print axioms ThinMatmul.Aspect.Family.step
#print axioms ThinMatmul.LiveChart.rows
#print axioms ThinMatmul.Cascade.Transfer.uniform
#print axioms ThinMatmul.Cascade.Transfer.sharp
#print axioms ThinMatmul.Cascade.Transfer.square
#print axioms ThinMatmul.Cascade.below_threshold
#print axioms ThinMatmul.Cascade.universal_thin
#print axioms ThinMatmul.Aspect.Scale.roots
#print axioms ThinMatmul.Aspect.Scale.total_work
#print axioms ThinMatmul.WordRAM.generate_ok
#print axioms ThinMatmul.WordRAM.Monic.field_result
#print axioms ThinMatmul.WordRAM.from_root
#print axioms ThinMatmul.WordRAM.Signed.from_template
#print axioms ThinMatmul.WordRAM.thin_factors
#print axioms ThinMatmul.WordRAM.Factors.packed
#print axioms ThinMatmul.WordRAM.Factors.signed
#print axioms ThinMatmul.WordRAM.eventual_thin
#print axioms ThinMatmul.Aspect.Scale.itinerary
#print axioms ThinMatmul.Aspect.Scale.Itinerary.independent
#print axioms ThinMatmul.Aspect.all_dimensions
#print axioms ThinMatmul.SmoothOrders.common_fourier_orders
#print axioms ThinMatmul.SmoothOrders.free_coordinates
#print axioms ThinMatmul.IntegralAlgebra.specialization
#print axioms ThinMatmul.IntegralAlgebra.cyclic_height
#print axioms ThinMatmul.IntegralAlgebra.prefix_scaling
#print axioms ThinMatmul.IntegralAlgebra.scale_fixed
#print axioms ThinMatmul.Aspect.fixed_shapes
#print axioms ThinMatmul.Aspect.growing_shapes
#print axioms ThinMatmul.Straight.all_areas
#print axioms ThinMatmul.WordRAM.wide_run
#print axioms ThinMatmul.WordRAM.time_uniform
#print axioms ThinMatmul.WordRAM.time_sharp
#print axioms ThinMatmul.WordRAM.time_curved
#print axioms ThinMatmul.WordRAM.ring_deadline
#print axioms ThinMatmul.WordRAM.monic_deadline
#print axioms ThinMatmul.WordRAM.signed_deadline
#print axioms ThinMatmul.Aspect.long_shapes
#print axioms ThinMatmul.Aspect.square_shapes
#print axioms ThinMatmul.WordRAM.image_ok
#print axioms ThinMatmul.WordRAM.Image.size_bound
#print axioms ThinMatmul.Cascade.rectangular_below
#print axioms ThinMatmul.Straight.Emit.lower_spec
#print axioms ThinMatmul.Straight.Bilinear.reorient_spec
#print axioms ThinMatmul.WordRAM.Last.monic_deadline
#print axioms ThinMatmul.WordRAM.Last.ring_deadline
#print axioms ThinMatmul.WordRAM.production
#print axioms ThinMatmul.WordRAM.complete
#print axioms ThinMatmul.IntegerChoice.curved
#print axioms ThinMatmul.IntegerChoice.thin
#print axioms ThinMatmul.IntegerChoice.curved_bits
#print axioms ThinMatmul.IntegerChoice.thin_bits
#print axioms ThinMatmul.Sampler.Greedy.graph_budget
#print axioms ThinMatmul.Sampler.Greedy.packet_budget
#print axioms ThinMatmul.Sampler.Greedy.packet_hits
#print axioms ThinMatmul.Sampler.Greedy.scanner_valid
#print axioms ThinMatmul.Straight.simultaneousCode_spec
#print axioms ThinMatmul.Straight.sparse_budget
#print axioms ThinMatmul.Sampler.Greedy.total_budget
#print axioms ThinMatmul.Sampler.Greedy.total_arithmetic
#print axioms ThinMatmul.IntegerChoice.thin_trace
#print axioms ThinMatmul.Straight.Tray.together_spec
#print axioms ThinMatmul.Straight.Batched.build_spec
#print axioms ThinMatmul.Straight.Tray.expandedCode_spec
#print axioms ThinMatmul.Straight.combineCode_spec
#print axioms ThinMatmul.Straight.produce
#print axioms ThinMatmul.Straight.Bilinear.permuteCode_spec
#print axioms ThinMatmul.Straight.Bilinear.tileCode_spec
#print axioms ThinMatmul.Straight.Bilinear.directCode_spec
#print axioms ThinMatmul.Straight.Bilinear.powerCode_spec
#print axioms ThinMatmul.Straight.Bilinear.tensorCode_spec
#print axioms ThinMatmul.WordRAM.checked_complete
#print axioms ThinMatmul.WordRAM.test_size
#print axioms ThinMatmul.WordRAM.generated_times
#print axioms ThinMatmul.WordRAM.Last.generated_times
#print axioms ThinMatmul.IntegerChoice.thin_witness
#print axioms ThinMatmul.IntegerChoice.curved_route
#print axioms ThinMatmul.SmoothOrders.Select.sample
#print axioms ThinMatmul.SmoothOrders.Select.coefficients_spec
#print axioms ThinMatmul.SmoothOrders.Select.solve_calls
#print axioms ThinMatmul.SmoothOrders.Select.solve_bits
#print axioms ThinMatmul.SmoothOrders.Select.joint_cost
#print axioms ThinMatmul.SmoothOrders.Select.joint_size
#print axioms ThinMatmul.SmoothOrders.order_code
#print axioms ThinMatmul.BatchBuilder.plainMap_spec
#print axioms ThinMatmul.BatchBuilder.project_spec
#print axioms ThinMatmul.Straight.panelCode_spec
#print axioms ThinMatmul.Straight.plug_spec
#print axioms ThinMatmul.Cascade.Level.script
#print axioms ThinMatmul.BudgetTransfer.three_step_script
#print axioms ThinMatmul.IntegerScale.uniform
#print axioms ThinMatmul.IntegerScale.integer_scales
#print axioms ThinMatmul.WordRAM.Tape.words
#print axioms ThinMatmul.WordRAM.Tape.word_bound
#print axioms ThinMatmul.WordRAM.Named.loaded
#print axioms ThinMatmul.WordRAM.Named.comparisons_le
#print axioms ThinMatmul.WordRAM.Backend.query
#print axioms ThinMatmul.WordRAM.Backend.accounted_last
#print axioms ThinMatmul.WordRAM.Backend.accounted_times
#print axioms ThinMatmul.WordRAM.Design.checked
#print axioms ThinMatmul.WordRAM.orders
#print axioms ThinMatmul.WordRAM.Orders.produce
#print axioms ThinMatmul.WordRAM.Orders.produce_last
#print axioms ThinMatmul.WordRAM.script_times
#print axioms ThinMatmul.WordRAM.Last.script_times
#print axioms ThinMatmul.IntegralPlain.Source.fuse_spec
#print axioms ThinMatmul.IntegralPlain.Source.signed
#print axioms ThinMatmul.IntegralPlain.ready
#print axioms ThinMatmul.IntegralPlain.chosen_spec
#print axioms ThinMatmul.WordRAM.log_steps
#print axioms ThinMatmul.WordRAM.half_bill
#print axioms ThinMatmul.WordRAM.orders_gap
#print axioms ThinMatmul.WordRAM.bounded_rate
#print axioms ThinMatmul.WordRAM.script_gap_time
#print axioms ThinMatmul.RationalStop.sequence_center
#print axioms ThinMatmul.RationalStop.Integer.hardwire
#print axioms ThinMatmul.BudgetTransfer.Grid.tables
#print axioms ThinMatmul.BudgetTransfer.Catalog.tests_and_packets
#print axioms ThinMatmul.BudgetTransfer.Realized.emitted
#print axioms ThinMatmul.Cascade.Compile.trials_three
#print axioms ThinMatmul.Cascade.Compile.machines
#print axioms ThinMatmul.WordRAM.fixed_supplier
#print axioms ThinMatmul.WordRAM.supplied_orders
#print axioms ThinMatmul.WordRAM.Supplier.Served.active
#print axioms ThinMatmul.WordRAM.Provision.priced_middle
#print axioms ThinMatmul.WordRAM.Provision.priced_last
#print axioms ThinMatmul.WordRAM.Flat.Archive.setup_bound
#print axioms ThinMatmul.WordRAM.Flat.Archive.copies_bound
#print axioms ThinMatmul.BudgetTransfer.Flat.finite_catalog
#print axioms ThinMatmul.BudgetTransfer.Flat.flatten_valid
#print axioms ThinMatmul.BudgetTransfer.Catalog.all_labels
#print axioms ThinMatmul.BudgetTransfer.AlgebraDots.projection_network
#print axioms ThinMatmul.WordRAM.Flat.Archive.paid
#print axioms ThinMatmul.WordRAM.Flat.Archive.visit_eq
#print axioms ThinMatmul.WordRAM.Flat.panelVisits_spec
#print axioms ThinMatmul.Cascade.Compile.Machine.every_trial
#print axioms ThinMatmul.Cascade.Compile.Machine.charged
#print axioms ThinMatmul.WordRAM.estimate_at
#print axioms ThinMatmul.Cascade.Compile.Machine.measured_total
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.visits
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.all_labels
#print axioms ThinMatmul.BudgetTransfer.Flat.Lookup.flattened_charge
#print axioms ThinMatmul.WordRAM.Flat.Archive.measured_bound
#print axioms ThinMatmul.WordRAM.Provision.measured_middle
#print axioms ThinMatmul.WordRAM.Provision.measured_last
#print axioms ThinMatmul.WordRAM.all_thin
#print axioms ThinMatmul.WordRAM.all_measured
#print axioms ThinMatmul.WordRAM.stable_orders
#print axioms ThinMatmul.Cascade.Compile.Machine.lookup_poly
#print axioms ThinMatmul.Cascade.Compile.Machine.paid_eq
#print axioms ThinMatmul.Cascade.Compile.Machine.paid_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.source_eq
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.independent
#print axioms ThinMatmul.Cascade.Compile.Machine.debits_poly
#print axioms ThinMatmul.Cascade.Compile.Machine.fees_bound
#print axioms ThinMatmul.WordRAM.charged_times
#print axioms ThinMatmul.WordRAM.both_charged
#print axioms ThinMatmul.Cascade.Compile.Enumerate.generated
#print axioms ThinMatmul.Cascade.Compile.Enumerate.size
#print axioms ThinMatmul.WordRAM.Supplier.registered
#print axioms ThinMatmul.WordRAM.fromRows_eq
#print axioms ThinMatmul.Cascade.Compile.Machine.frozen_budget
#print axioms ThinMatmul.WordRAM.Flat.Frame.physical_calls
#print axioms ThinMatmul.WordRAM.Flat.Frame.physical_eq
#print axioms ThinMatmul.WordRAM.Flat.Archive.physical_bound
#print axioms ThinMatmul.WordRAM.Flat.Archive.physical_total
#print axioms ThinMatmul.Cascade.Compile.inspection_bound
#print axioms ThinMatmul.WordRAM.Flat.Frame.compile_bits
#print axioms ThinMatmul.WordRAM.Flat.Frame.load_ok
#print axioms ThinMatmul.Cascade.Compile.Guarded.cheap_iff
#print axioms ThinMatmul.Cascade.Compile.Guarded.uniform_search
#print axioms ThinMatmul.Cascade.Compile.Guarded.shared_count
#print axioms ThinMatmul.Cascade.Compile.Guarded.shared_run
#print axioms ThinMatmul.BudgetTransfer.GradeLaw.denominator
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.live_paths
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.uniform_charge
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.uniform_labels
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.raw
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.uniform_debit
#print axioms ThinMatmul.Cascade.Compile.Guarded.uniform_area
#print axioms ThinMatmul.WordRAM.Flat.Archive.bit_program
#print axioms ThinMatmul.WordRAM.Flat.Freeze.fee_le
#print axioms ThinMatmul.WordRAM.Flat.Freeze.Ingress.assemble
#print axioms ThinMatmul.WordRAM.Flat.Freeze.stream_run
#print axioms ThinMatmul.WordRAM.Flat.Freeze.Source.setup
#print axioms ThinMatmul.WordRAM.Flat.Freeze.scan_fin
#print axioms ThinMatmul.WordRAM.Flat.Freeze.flip_ok
#print axioms ThinMatmul.WordRAM.graded_gap
#print axioms ThinMatmul.WordRAM.graded_orders
#print axioms ThinMatmul.WordRAM.graded_clock
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.source_size
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.charged
#print axioms ThinMatmul.BudgetTransfer.Flat.Entry.project_safe
#print axioms ThinMatmul.BudgetTransfer.Flat.Bank.sound
#print axioms ThinMatmul.BudgetTransfer.Flat.Bank.short
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.compact_valid
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.compact_guard
#print axioms ThinMatmul.BudgetTransfer.Flat.short_row
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.positive
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.reg_guard
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.rendered
#print axioms ThinMatmul.BudgetTransfer.Flat.Book.post_bound
#print axioms ThinMatmul.BudgetTransfer.Flat.connection_limit
#print axioms ThinMatmul.BudgetTransfer.postPrice_bound
#print axioms ThinMatmul.BudgetTransfer.postPrice_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.scan_poly
#print axioms ThinMatmul.WireNames.write_labels
#print axioms ThinMatmul.WordRAM.Flat.Registers.Wiring.deliver
#print axioms ThinMatmul.BudgetTransfer.Flat.prepare
#print axioms ThinMatmul.BudgetTransfer.Flat.Sweep.vanishing
#print axioms ThinMatmul.BudgetTransfer.Flat.Sweep.tested
#print axioms ThinMatmul.Cascade.Compile.Guarded.seeded
#print axioms ThinMatmul.Cascade.Compile.Guarded.materialized
#print axioms ThinMatmul.WordRAM.time_scaled
#print axioms ThinMatmul.BudgetTransfer.Flat.Stored.restore
#print axioms ThinMatmul.WordRAM.Literal.pull_eq
#print axioms ThinMatmul.WordRAM.Literal.slice_eq
#print axioms ThinMatmul.WordRAM.Literal.recover
#print axioms ThinMatmul.WordRAM.Literal.loaded
#print axioms ThinMatmul.WordRAM.stored_clock

#print axioms ThinMatmul.BudgetTransfer.Flat.Data.receipt
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.operands
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.firstSupply
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.vectorSupply
#print axioms ThinMatmul.RawPort.RawCode.tape_exact
#print axioms ThinMatmul.RawPort.Repair.paidDecoder
#print axioms ThinMatmul.RawPort.firstPlus
#print axioms ThinMatmul.RawPort.packet
#print axioms ThinMatmul.Cascade.Compile.Guarded.seeded_bits
#print axioms ThinMatmul.Cascade.Compile.Guarded.order_bit_degree
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.generate
#print axioms ThinMatmul.ChainRows.matrix_ribbon
#print axioms ThinMatmul.ChainRows.Prefix.Machine.Space.Recipe.parallel
#print axioms ThinMatmul.LiveChart.Cut.getLocal
#print axioms ThinMatmul.LiveChart.Front.Position.eq_advance
#print axioms ThinMatmul.Cascade.Compile.Guarded.from_dimensions
#print axioms ThinMatmul.Cascade.Compile.Guarded.generated_search
#print axioms ThinMatmul.Cascade.Compile.Guarded.Scales.run_eq
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.archive
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.batch_eq
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.pathBill_bound
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.receipt
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.bitReceipt
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.numbered
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.kits
#print axioms ThinMatmul.BudgetTransfer.Flat.primeCost_poly
#print axioms ThinMatmul.LiveCap.Inventory.fast_eq
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.actual
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.limit_poly
#print axioms ThinMatmul.IntegralAlgebra.Digits.enumerate
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.evaluate
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.fullReceipt
#print axioms ThinMatmul.BudgetTransfer.Flat.pageFull_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.render_seed
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.tight_eq
#print axioms ThinMatmul.Cascade.Compile.Guarded.Scales.correct
#print axioms ThinMatmul.Cascade.Compile.Guarded.generated_clock
#print axioms ThinMatmul.IntegralAlgebra.Digits.factor_spec
#print axioms ThinMatmul.IntegralAlgebra.Digits.trivial_factor
#print axioms ThinMatmul.IntegralAlgebra.Digits.setup_degree
#print axioms ThinMatmul.IntegralAlgebra.Modular.congruent
#print axioms ThinMatmul.IntegralAlgebra.Modular.multiply
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.polynomial
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.batch_polynomial
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.power_entry
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.forward_entry
#print axioms ThinMatmul.IntegralAlgebra.Recover.selected_exact
#print axioms ThinMatmul.IntegralAlgebra.Modular.IntegerPage.file_eq
#print axioms ThinMatmul.IntegralAlgebra.Modular.IntegerPage.file_height
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.packet_rows
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.column_rows
#print axioms ThinMatmul.IntegralAlgebra.Modular.Charge.traffic
#print axioms ThinMatmul.IntegralAlgebra.Recover.Radix.complete
#print axioms ThinMatmul.IntegralAlgebra.Recover.Radix.checked
#print axioms ThinMatmul.IntegralAlgebra.Recover.Radix.limit_poly
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.initial_ok
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.table
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.issue_cost
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.issue_table
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.price_poly
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.root_poly
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.packet_emits
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.columns_emit
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.actual
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Emits.evaluate
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.program_length
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.scan_exact
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.scanPrice_poly
#print axioms ThinMatmul.IntegralAlgebra.Recover.Radix.write_exact
#print axioms ThinMatmul.IntegralAlgebra.Recover.Radix.fileLimit_poly
#print axioms ThinMatmul.LiveCap.Inventory.Meter.selector_width
#print axioms ThinMatmul.LiveCap.Inventory.Meter.ticket_checked
#print axioms ThinMatmul.LiveCap.Inventory.Meter.choose_paid
#print axioms ThinMatmul.LiveCap.Inventory.Meter.priceCap_poly
#print axioms ThinMatmul.IntegralAlgebra.Recover.Radix.issued
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.vectorBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.exportLimit_poly
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.actual
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.price_poly
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.prepare_le
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.Mask.coord_ok
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.windowGrade
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.atStage
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.atFrame
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.fromRow
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.windowList
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.from_windows
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.describe_eq
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.describe_size
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.centerRun_cost
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.points
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.board_ok
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.board_table
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.table_poly
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.priced_pair
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.all_parts
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.partition_price
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.grid_paid
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.print_price
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.print_table
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.column_bound
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.rootCharge_le
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.records_page
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.records_le
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.columnBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.columnLimit_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.addressBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.addressLimit_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.xFrameBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.xLimit_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.address_block
#print axioms ThinMatmul.LiveCap.Inventory.Address.ticket
#print axioms ThinMatmul.LiveCap.Inventory.Address.Build.execute_exact
#print axioms ThinMatmul.LiveCap.Inventory.Address.Code.correct
#print axioms ThinMatmul.LiveCap.Inventory.Address.price_poly
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.materialize_eq
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.frame_exact
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.budget_polynomial
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.actual
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.group
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.totalFee_poly
#print axioms ThinMatmul.Cascade.Compile.Guarded.Scales.extra_bound
#print axioms ThinMatmul.WordRAM.generated_clock
#print axioms ThinMatmul.WordRAM.Graded.generate_eq
#print axioms ThinMatmul.WordRAM.Graded.fee_eq
#print axioms ThinMatmul.WordRAM.Graded.plans_eq
#print axioms ThinMatmul.Cascade.Compile.Guarded.Origin.same
#print axioms ThinMatmul.Cascade.Compile.Guarded.Issued.covered
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.wires_page
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.wires_le
#print axioms ThinMatmul.BudgetTransfer.Flat.wireLimit_poly
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.prepare_eq
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.prepare_le
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.chartRow_eq
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.actual_table
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.issue_grades
#print axioms ThinMatmul.BudgetTransfer.Flat.chart_block
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.chartBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.chartLimit_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.shortBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.shortLimit_poly
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.lookups_le
#print axioms ThinMatmul.BudgetTransfer.Flat.lookupLimit_poly
#print axioms ThinMatmul.LiveChart.Cost.layout_exact
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.column_groups
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.column_run
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.short_price
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.shortLimit_poly
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.scalar_product
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.actual_grid
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.actual_charge
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.print_charge
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.printed
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.complete
#print axioms ThinMatmul.WordRAM.ranked_source
#print axioms ThinMatmul.WordRAM.ranked_thin
#print axioms ThinMatmul.WordRAM.paired_gap
#print axioms ThinMatmul.WordRAM.ThinRank.covers
#print axioms ThinMatmul.WordRAM.ThinRank.fits
#print axioms ThinMatmul.WordRAM.ThinRank.quotient_floor
#print axioms ThinMatmul.WordRAM.Offer.counts
#print axioms ThinMatmul.WordRAM.Graded.ranked_eq
#print axioms ThinMatmul.WordRAM.Graded.searchFee_eq
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.active_grades
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.chart_grades
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.number_ok
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.number_table
#print axioms ThinMatmul.IntegralAlgebra.Initial.Replay.GradeMeter.number_bounded
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.wired_issue
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.print_full_charge
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.full_charge
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.connected_parts
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.outer_page
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.source_page
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.source_le
#print axioms ThinMatmul.BudgetTransfer.Flat.sourceLimit_poly
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool.runLeg_eq
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool.before_division
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Pool.runLeg_le
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.form_eq
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.form_le
#print axioms ThinMatmul.ChainRows.Prefix.Outer.actual
#print axioms ThinMatmul.ChainRows.Prefix.Outer.bill_table
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.rowBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.rowLimit_poly
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport.headers_ok
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.Transport.headers_cost
#print axioms ThinMatmul.ChainRows.Prefix.HistoryCost.WireCost.measured_le
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.transport_le
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.transport_page
#print axioms ThinMatmul.BudgetTransfer.Flat.transportLimit_poly
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.crt_bound
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.grid_build
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.publicBoundary_eq
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.plotted_run
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.plotted_groups
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.total_charge
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.print_total_charge
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.crtBill_le
#print axioms ThinMatmul.BudgetTransfer.Flat.crtLimit_poly
#print axioms ThinMatmul.IntegralAlgebra.Modular.Expr.Select.Numeric.actual_wires
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.rowSetup
#print axioms ThinMatmul.ChainRows.Prefix.Outer.licensed
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.generated_boundary
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.boundary_clock
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.Engine.seedBuild_eq
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.seedTrial_eq
#print axioms ThinMatmul.BudgetTransfer.Flat.Paid.packed_reader
#print axioms ThinMatmul.BudgetTransfer.Flat.Tilt.Balance.prepare_eq
#print axioms ThinMatmul.BudgetTransfer.Flat.Tilt.Balance.prepare_zero
#print axioms ThinMatmul.BudgetTransfer.Flat.Data.vectors_exact
#print axioms ThinMatmul.BudgetTransfer.Flat.Entry.calculate_wide
#print axioms ThinMatmul.BudgetTransfer.Flat.Entry.wide_coefficient_widths
#print axioms ThinMatmul.BudgetTransfer.Flat.Tilt.Paid.directBezout_le
#print axioms ThinMatmul.BudgetTransfer.Flat.Tilt.Paid.directExtraCost_le
#print axioms ThinMatmul.BudgetTransfer.Flat.Tilt.Paid.directCost_le
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.Stations.secure
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.source_controlled
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.policyCharge_controlled
#print axioms ThinMatmul.Cascade.Compile.Guarded.First.Engine.face_le
#print axioms ThinMatmul.WordRAM.WideRun.meter
#print axioms ThinMatmul.Aspect.Scale.Engine.circuit_spec
#print axioms ThinMatmul.Border.Tail.variance
#print axioms ThinMatmul.Border.Tree.error
#print axioms ThinMatmul.Border.Tree.partition
#print axioms ThinMatmul.Border.Ranked.iff
#print axioms ThinMatmul.Border.border_seed
#print axioms ThinMatmul.OneGrid.finite_list
#print axioms ThinMatmul.OneGrid.Square.product_eq
#print axioms ThinMatmul.OneGrid.Square.first_form
#print axioms ThinMatmul.Border.convolution_rank
#print axioms ThinMatmul.Border.Tri.split
#print axioms ThinMatmul.Border.separate
#print axioms ThinMatmul.Border.binary
#print axioms ThinMatmul.Border.Policy.interval
#print axioms ThinMatmul.Border.Series.interval
#print axioms ThinMatmul.Border.Group.transfer
#print axioms ThinMatmul.Border.Route.finish
#print axioms ThinMatmul.Border.Model.Follows.event
#print axioms ThinMatmul.Border.March.pass
#print axioms ThinMatmul.Border.Dyad.time
#print axioms ThinMatmul.Border.Refresh.block_price
#print axioms ThinMatmul.Border.Refresh.mode
#print axioms ThinMatmul.Border.Refresh.splitDraws
#print axioms ThinMatmul.Border.Refresh.border_gains
#print axioms ThinMatmul.Border.Refresh.occupy
#print axioms ThinMatmul.Border.Refresh.by_codes
#print axioms ThinMatmul.Border.Refresh.global_mass
#print axioms ThinMatmul.Border.all_shapes
#print axioms ThinMatmul.Border.square_bound
#print axioms ThinMatmul.Aspect.uniform_columns
#print axioms ThinMatmul.Aspect.above
#print axioms ThinMatmul.Aspect.Splits.Mesh.decode_ok
#print axioms ThinMatmul.Aspect.Splits.Mesh.decode_exact
#print axioms ThinMatmul.Aspect.Splits.Mesh.perturb
#print axioms ThinMatmul.Aspect.Splits.Mesh.sorted_free
#print axioms ThinMatmul.Aspect.Splits.Mesh.candidate_count
#print axioms ThinMatmul.Aspect.Splits.Mesh.approximate
#print axioms ThinMatmul.Aspect.Mesh.supply
#print axioms ThinMatmul.Aspect.Mesh.records_bound
#print axioms ThinMatmul.Aspect.Mesh.encodable
#print axioms ThinMatmul.Aspect.Mesh.menu_complete
#print axioms ThinMatmul.Aspect.Mesh.invoice
#print axioms ThinMatmul.Aspect.Mesh.build
#print axioms ThinMatmul.Aspect.Mesh.generated
#print axioms ThinMatmul.Aspect.Mesh.Script.work_eleven
#print axioms ThinMatmul.Aspect.Mesh.Script.fee_eleven
#print axioms ThinMatmul.Aspect.Mesh.charge_bound
#print axioms ThinMatmul.Aspect.Mesh.affordable
#print axioms ThinMatmul.Aspect.Mesh.paid
#print axioms ThinMatmul.Aspect.Mesh.time
#print axioms ThinMatmul.Aspect.Mesh.clock
#print axioms ThinMatmul.Aspect.Mesh.columns
#print axioms ThinMatmul.Aspect.Mesh.correct
#print axioms ThinMatmul.Aspect.Mesh.integer_sides
#print axioms ThinMatmul.Aspect.Mesh.billing
#print axioms ThinMatmul.Aspect.Mesh.scan_bound
#print axioms ThinMatmul.Aspect.Mesh.scan_eq
#print axioms ThinMatmul.Aspect.Mesh.safe_parse
#print axioms ThinMatmul.Aspect.Mesh.GuardCost.billed
#print axioms ThinMatmul.Aspect.Mesh.Clocks.choose_eq
#print axioms ThinMatmul.Aspect.Mesh.Clocks.operands
#print axioms ThinMatmul.Aspect.Mesh.Clocks.loan_bound
#print axioms ThinMatmul.Aspect.Mesh.Clocks.lane_cost
#print axioms ThinMatmul.Aspect.Mesh.Clocks.allocated
#print axioms ThinMatmul.Aspect.Splits.Mesh.Generate.enumerate_eq
#print axioms ThinMatmul.Aspect.Splits.Mesh.Generate.enumerate_cost
#print axioms ThinMatmul.Aspect.Splits.Mesh.Generate.look_eq
#print axioms ThinMatmul.Aspect.Mesh.Trace.charge_poly
#print axioms ThinMatmul.Aspect.Mesh.Emit.bill
#print axioms ThinMatmul.Aspect.Mesh.layoutFee_poly
#print axioms ThinMatmul.Aspect.Mesh.jointFee_poly
#print axioms ThinMatmul.Aspect.Mesh.emitFee_poly
#print axioms ThinMatmul.Aspect.Splits.Mesh.decoded_bill
#print axioms ThinMatmul.WordRAM.Fixed.least
#print axioms ThinMatmul.WordRAM.Fixed.components
#print axioms ThinMatmul.WordRAM.Fixed.combine
#print axioms ThinMatmul.WordRAM.Fixed.precision
#print axioms ThinMatmul.WordRAM.Fixed.exact_product
#print axioms ThinMatmul.WordRAM.Fixed.thin
#print axioms ThinMatmul.WordRAM.Fixed.columns
#print axioms ThinMatmul.WordRAM.generated_signed
#print axioms ThinMatmul.Aspect.Mesh.Field.execute
#print axioms ThinMatmul.WordRAM.Input.changes
#print axioms ThinMatmul.WordRAM.Input.flag_flip
#print axioms ThinMatmul.WordRAM.Input.every_word
#print axioms ThinMatmul.WordRAM.Input.cost
#print axioms ThinMatmul.WordRAM.Input.lower
#print axioms ThinMatmul.WordRAM.Input.last_aligned
#print axioms ThinMatmul.WordRAM.Input.last_lower
#print axioms ThinMatmul.WordRAM.Input.binary_injective
#print axioms ThinMatmul.WordRAM.issued_source
#print axioms ThinMatmul.WordRAM.issued_thin
#print axioms ThinMatmul.WordRAM.IntegerSource.paid
#print axioms ThinMatmul.WordRAM.IntegerSource.restore
#print axioms ThinMatmul.WordRAM.generated_field
#print axioms ThinMatmul.WordRAM.generated_ring
#print axioms ThinMatmul.Aspect.Mesh.Field.clock
#print axioms ThinMatmul.WordRAM.Fixed.clock
#print axioms ThinMatmul.Aspect.Mesh.Trace.Replay.collected
#print axioms ThinMatmul.Aspect.Mesh.Trace.Replay.valid
#print axioms ThinMatmul.Aspect.Mesh.Trace.Replay.unpack
#print axioms ThinMatmul.Aspect.Mesh.Trace.Replay.supply_eq
#print axioms ThinMatmul.WordRAM.Input.optimal
#print axioms ThinMatmul.WordRAM.Uniform.field
#print axioms ThinMatmul.WordRAM.uniform_field
#print axioms ThinMatmul.WordRAM.Uniform.transition_rate
#print axioms ThinMatmul.WordRAM.Uniform.early_field
#print axioms ThinMatmul.WordRAM.Uniform.switch_bound
#print axioms ThinMatmul.WordRAM.Uniform.compiled
#print axioms ThinMatmul.Aspect.Mesh.Trace.Replay.funded
#print axioms ThinMatmul.Aspect.Mesh.Field.rooted
#print axioms ThinMatmul.Aspect.Mesh.Field.Run.price
#print axioms ThinMatmul.Aspect.Mesh.Transition.time
#print axioms ThinMatmul.Aspect.Mesh.Transition.root_side
#print axioms ThinMatmul.Aspect.Mesh.Transition.roots
#print axioms ThinMatmul.WordRAM.Uniform.ring
#print axioms ThinMatmul.WordRAM.Uniform.signed
#print axioms ThinMatmul.WordRAM.uniform_ring
#print axioms ThinMatmul.WordRAM.uniform_signed
#print axioms ThinMatmul.WordRAM.Uniform.transition_plain
#print axioms ThinMatmul.Aspect.Mesh.Transition.ring_all
#print axioms ThinMatmul.Aspect.Mesh.Transition.signed_all
#print axioms ThinMatmul.Aspect.Mesh.Transition.Cover.total
#print axioms ThinMatmul.Aspect.Mesh.Field.integral
#print axioms ThinMatmul.Aspect.Mesh.Field.integer_cut
#print axioms ThinMatmul.Aspect.Mesh.Field.one_cut
#print axioms ThinMatmul.Border.cyclic
#print axioms ThinMatmul.Border.columns_bound
#print axioms ThinMatmul.Border.columns_le
#print axioms ThinMatmul.Border.columns_large
#print axioms ThinMatmul.Aspect.Mesh.Field.Run.program
#print axioms ThinMatmul.Aspect.Mesh.Field.generated
#print axioms ThinMatmul.Aspect.Mesh.Transition.ring_program
#print axioms ThinMatmul.Aspect.Mesh.Transition.signed_program
#print axioms ThinMatmul.Aspect.Mesh.Transition.Proof.started
#print axioms ThinMatmul.Aspect.Mesh.Transition.Proof.stamp
#print axioms ThinMatmul.Aspect.Mesh.Transition.launch_ok
#print axioms ThinMatmul.Border.Tail.expectation
#print axioms ThinMatmul.Border.Tail.Chosen.centered
#print axioms ThinMatmul.Border.Tail.Chosen.precise
#print axioms ThinMatmul.Border.Tail.shared
#print axioms ThinMatmul.Border.Tail.half_fraction
#print axioms ThinMatmul.Border.Tail.Chosen.batch
#print axioms ThinMatmul.Border.Tail.paired_gains
#print axioms ThinMatmul.RunLoans.packing_batches
#print axioms ThinMatmul.BudgetTransfer.Packed.distinct_points
#print axioms ThinMatmul.Cascade.combining_copies
#print axioms ThinMatmul.Cascade.below_cutoff
#print axioms ThinMatmul.Cascade.product_cutoff
#print axioms ThinMatmul.BudgetTransfer.first_input_map
#print axioms ThinMatmul.BudgetTransfer.orders_fit
#print axioms ThinMatmul.BudgetTransfer.routed_map
#print axioms ThinMatmul.BudgetTransfer.reserved_choice
#print axioms ThinMatmul.BudgetTransfer.Packed.seed_power
#print axioms ThinMatmul.BudgetTransfer.Packed.Loaders.readers_power
#print axioms ThinMatmul.BudgetTransfer.Packed.window_power
#print axioms ThinMatmul.BudgetTransfer.Packed.chain_power
#print axioms ThinMatmul.Gains.balancing_real
#print axioms ThinMatmul.WordRAM.ResidueLayout.coefficient_time
#print axioms ThinMatmul.WordRAM.ResidueLayout.room
#print axioms ThinMatmul.WordRAM.ResidueLayout.d_one
#print axioms ThinMatmul.Border.Tail.Toss.Root.failure
#print axioms ThinMatmul.Border.Tail.Toss.Root.exact_reward
#print axioms ThinMatmul.Border.columns_ceil
#print axioms ThinMatmul.Border.Occupancy.multi_lower
#print axioms ThinMatmul.Border.Grow.schedule
#print axioms ThinMatmul.Border.Grow.setup
#print axioms ThinMatmul.Border.Grow.pay_size
#print axioms ThinMatmul.Border.Grow.advance
#print axioms ThinMatmul.Border.Grow.reward
#print axioms ThinMatmul.Border.Grow.pay
#print axioms ThinMatmul.Border.Grow.finish
#print axioms ThinMatmul.Border.Grow.induct
#print axioms ThinMatmul.Border.Grow.supply
#print axioms ThinMatmul.Border.Grow.border_threshold
#print axioms ThinMatmul.Border.Grow.border_square
#print axioms ThinMatmul.Border.Grow.border_floor_bound
#print axioms ThinMatmul.Border.Grow.error_tendsto
#print axioms ThinMatmul.Border.Grow.power_deficit
#print axioms ThinMatmul.Border.Grow.extra_width
#print axioms ThinMatmul.Border.Grow.deficit_width
#print axioms ThinMatmul.Border.Grow.Window.deficit
#print axioms ThinMatmul.Border.Grow.Window.surplus
#print axioms ThinMatmul.Border.Occupancy.multi_tail
