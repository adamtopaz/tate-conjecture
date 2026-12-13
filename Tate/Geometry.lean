module

public import Tate.IntegralTate
import OAI.NumberTheory.Transcendence.Geo.An.Algebraize
import OAI.NumberTheory.Transcendence.Geo.An.Chow
import OAI.NumberTheory.Transcendence.Geo.An.CutOut
import OAI.NumberTheory.Transcendence.Geo.An.ParamSmooth
import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Canonical
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Connection
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kernel
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Kodaira
import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Sections
import OAI.NumberTheory.Transcendence.PeriodRelations.Proofs.ChernClasses
import OAI.NumberTheory.Transcendence.Proofs.GeometricComparisons
import OAI.NumberTheory.Transcendence.Proofs.GeometricPeriodFields

/-!
# Closed geometric inputs

The mixed comparison includes the Hodge comparison used for projective
schemes. We use the geometric proofs directly. For Picard algebraization
and the kernel theorem we apply the same steps as the upstream assemblies
`PeriodRelations.Proofs.PicardAlgebraization` and
`PeriodRelations.Proofs.HilbertFunctions`.
-/

namespace Tate.Inputs

open OAI.NumberTheory.Transcendence PeriodRelations

private theorem detects :
    Analytic.IntegralClassDetects :=
  @Analytic.IntegralClassDetects.assemblyStep
    (@Analytic.DrCmp.assembled)

private theorem smoothChow :
    Analytic.SmoothChow :=
  @Analytic.SmoothChow.assemblyStep

private theorem paramSmooth :
    Analytic.ParamSmooth :=
  @Analytic.ParamSmooth.assemblyStep

private theorem algebraizeEmbedding :
    Analytic.AlgebraizeEmbedding :=
  @Analytic.AlgebraizeEmbedding.assemblyStep
    (@smoothChow)
    (@paramSmooth)

private theorem algebraizeMap :
    Analytic.AlgebraizeMap :=
  @Analytic.AlgebraizeMap.assemblyStep
    (@algebraizeEmbedding)

private theorem kodaira : Kodaira.Results :=
  @Kodaira.Results.of_hypotheses detects

public theorem algebraization : Picard.Algebraization :=
  @Picard.Algebraization.of_hypotheses algebraizeMap QC.GAGA.assembled kodaira

private theorem ample : Picard.AmpleCriterion :=
  @Picard.AmpleCriterion.of_hypotheses Betti.AnRegular.assembled Analytic.SmoothResolution.assembled
    QC.GAGA.assembled kodaira

private theorem fsClass : Picard.FSClass :=
  @Picard.FSClass.of_hypotheses Betti.AnRegular.assembled Analytic.SmoothResolution.assembled

private theorem bounded : Picard.BoundedKernel :=
  @Picard.BoundedKernel.of_hypotheses Picard.ChernLaws.assembled QC.CohFinite.assembled.{0}
    ample fsClass kodaira Kodaira.Existence.of_hypotheses

public theorem kernels : Picard.Kernels :=
  @Picard.Kernels.of_hypotheses Picard.ChernLaws.assembled Betti.AnRegular.assembled
    Cell.HBFinite.assembled EtaleAnFacts.assembled ZigComparison.assembled
    ArtinComparison.assembled Analytic.Connectivity.assembled bounded

public theorem chern : Picard.ChernLaws := Picard.ChernLaws.assembled
public theorem connectivity : Analytic.Connectivity := Analytic.Connectivity.assembled
public theorem regular : Betti.AnRegular := Betti.AnRegular.assembled
public theorem artin : ArtinKit := ArtinKit.assembled
public theorem archTate : MumfordTate.ArchTateTheory := MumfordTate.ArchTateTheory.assembled
public theorem hodge : Geo.HodgeComparison := Geo.HodgeComparison.assembled
public theorem mixed : Geo.Mixed := Geo.Mixed.assembled
public theorem resolution : Resolution := Resolution.assembled
public theorem poincare : Betti.Poincare := Betti.Poincare.assembled
public theorem kunB : Cell.KunB := Cell.KunB.assembled
public theorem bettiPair : Cube.BettiPair := Cube.BettiPair.assembled

end Tate.Inputs
