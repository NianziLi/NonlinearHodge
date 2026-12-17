import ComplexFiberBundle.Geometry.HodgeVariation.HiggsParameterBaseChange

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
namespace Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E Z ι κ η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

variable {X Y V : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace V]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
  (A : Atlas V E X G ι) (c : κ → OpenPartialHomeomorph X ℂ) (H : Charts G Z η) (e : η)

/-- An isomorphism class of stable holomorphic principal Higgs bundles on
the fixed smooth bundle A. Its local trivializations are recorded by
existence of a holomorphic frame atlas over a point. This is the usual
local triviality condition on objects, with no lift of a moduli chart. -/
def HasFrames (q : stableClasses A c H e F) : Prop :=
  represents (D := Parameter.affine 0) F (fun _ => A) (fun _ => c) H e (fun _ => q)

abbrev Fiber := {q : stableClasses A c H e F // HasFrames F A c H e q}

def fixed : Plots (Fiber F A c H e) :=
  fun D q => represents (D := D) F (fun _ => A) (fun _ => c) H e (fun t => (q t).val)

theorem fixed_stable : ParamStable (fixed F A c H e) := by
  intro D R q k h hk
  exact represents_precomp (D := D) F (fun _ => A) (fun _ => c) H e
    (fun t => (q t).val) h k hk

theorem fixed_const : Descent.Constants (fixed F A c H e) := by
  intro D z
  let Q := Parameter.affine 0
  let o : Q.Pts := ⟨0,Set.mem_univ _⟩
  have ho : ParamHol D Q (fun _ => o) :=
    ⟨continuous_const,fun _ => ⟨fun _ => o.val,
      Eventually.of_forall (fun _ => differentiableAt_const _),
      Eventually.of_forall (fun _ => rfl)⟩⟩
  exact represents_precomp (D := Q) F (fun _ => A) (fun _ => c) H e
    (fun _ => z.val) z.property (fun _ => o) ho

/-- The smooth locus of the fixed-curve quotient. -/
def Good (z : Fiber F A c H e) : Prop :=
  ∃ C : GeometricChart (fixed F A c H e), z ∈ range C.c

abbrev GoodFiber := Subtype (Good F A c H e)

def fiberPlots : Plots (GoodFiber F A c H e) :=
  inducedPlots (ChartPlot (fixed F A c H e)) Subtype.val

theorem good_iff (z : Fiber F A c H e) :
    Good F A c H e z ↔ RegularPoint (Saturated (fixed F A c H e)) z :=
  geometricChart_iff_regular (fixed_stable F A c H e) z

theorem fixed_descent :
    Descent.Corepresents (fixed F A c H e) (Saturated (fixed F A c H e)) ∧
    Descent.ReducedSpace (fiberPlots F A c H e) := by
  let r := fixed F A c H e
  refine ⟨Descent.effective (fixed_stable F A c H e) (fixed_const F A c H e),?_⟩
  have he : fiberPlots F A c H e =
      inducedPlots (Saturated r) (fun z : GoodFiber F A c H e => z.val) := by
    funext P q
    apply propext
    exact ⟨fun hp => ChartPlot.saturated hp, fun hp => ChartPlot.of_saturated
      (fixed_stable F A c H e) hp (fun t => (good_iff F A c H e _).mp (q t).property)⟩
  rw [he]
  have hg : Good F A c H e = RegularPoint (Saturated r) :=
    funext fun z => propext (good_iff F A c H e z)
  unfold GoodFiber
  rw [hg]
  exact Descent.regular_locus_reduced _

variable (a : Y ≃ₜ X)
local notation "A'" => markedPullbackAtlas a A
local notation "c'" => markedCurveCharts a c

/-- The inverse of this map pulls back from X to Y. We use the inverse
marking a so that the forward direction is pullback along a.symm. -/
def toMarked : Fiber F A' c' H e ≃ Fiber F A c H e :=
  (markedClassEquiv a A c H e F).symm.subtypeEquiv fun x =>
    (represents_push (D := Parameter.affine 0) F (fun _ => a) (fun _ => A)
      (fun _ => c) H e (fun _ => x)).symm

theorem fixed_toMarked (D : Parameter) (q : D.Pts → Fiber F A' c' H e)
    (hq : fixed F A' c' H e D q) :
    fixed F A c H e D (fun t => toMarked F A c H e a (q t)) :=
  (represents_push (D := D) F (fun _ => a) (fun _ => A)
      (fun _ => c) H e (fun t => (q t).val)).mpr hq

theorem fixed_fromMarked (D : Parameter) (q : D.Pts → Fiber F A c H e)
    (hq : fixed F A c H e D q) :
    fixed F A' c' H e D (fun t => (toMarked F A c H e a).symm (q t)) :=
  (represents_pull (D := D) F (fun _ => a) (fun _ => A)
      (fun _ => c) H e (fun t => (q t).val)).mpr hq

theorem good_marked (x : Fiber F A' c' H e) :
    Good F A' c' H e x ↔ Good F A c H e (toMarked F A c H e a x) := by
  rw [good_iff,good_iff]
  exact regularEquiv (toMarked F A c H e a) (fixed_toMarked F A c H e a)
    (fixed_fromMarked F A c H e a) x

def fiberMap : GoodFiber F A' c' H e ≃ GoodFiber F A c H e :=
  (toMarked F A c H e a).subtypeEquiv (good_marked F A c H e a)

theorem fiberMap_bihol :
    (∀ D q, fiberPlots F A' c' H e D q →
      fiberPlots F A c H e D (fun t => fiberMap F A c H e a (q t))) ∧
    (∀ D q, fiberPlots F A c H e D q →
      fiberPlots F A' c' H e D (fun t => (fiberMap F A c H e a).symm (q t))) := by
  constructor
  · intro D q hq
    refine quotientHol_chart (fixed_stable F A c H e) (toMarked F A c H e a)
      (quotientHol_of_families _ (fixed_toMarked F A c H e a))
      (q := fun t => (q t).val) hq ?_
    intro t
    exact (good_iff F A c H e _).mp (fiberMap F A c H e a (q t)).property
  · intro D q hq
    refine quotientHol_chart (fixed_stable F A' c' H e) (toMarked F A c H e a).symm
      (quotientHol_of_families _ (fixed_fromMarked F A c H e a))
      (q := fun t => (q t).val) hq ?_
    intro t
    exact (good_iff F A' c' H e _).mp ((fiberMap F A c H e a).symm (q t)).property

end Marked
end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
end
