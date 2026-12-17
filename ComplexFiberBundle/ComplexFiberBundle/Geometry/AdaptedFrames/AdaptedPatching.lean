import ComplexFiberBundle.Geometry.HolomorphicConnections.RelativePatching
import ComplexFiberBundle.Cohomology.KodairaSpencer.KodairaSpencer

/-! # Assembling the fiberwise holomorphic lifts in the adapted calculus -/

noncomputable section

open TopologicalSpace Filter
open scoped Manifold Topology BigOperators

set_option maxHeartbeats 1500000

namespace NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus

open CoverDolbeault SplittingCochains

universe u v
variable {X S E B V ι : Type u} {κ : Type v}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B] [IsScalarTower ℝ ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace S] [ChartedSpace B S]
  {f : X → S} {U : OpenCover X ι} [FiniteDimensional ℂ B] [FiniteDimensional ℂ V]
  {k : Atlas (E := E) (B := B) f U V} (C : Calculus k)

local notation "df" => TangentSequence.projection (E := E) (B := B) f

variable (ρ : SmoothPartitionOfUnity κ 𝓘(ℝ,B) S Set.univ)
  (a : κ → (x : X) → Ambient (E := E) (B := B) f x)

/-- The coefficient of a supplied local lift, read in the fixed test
chart. Off the chart target its extension is immaterial. -/
def localLiftComponent (j : κ) (i : ι) (b : B) (φ : Module.Dual ℂ V)
    (p : B × V) : ℂ := by
  classical
  exact if hp : p ∈ (k.chart i).target then
    let y := (k.chart i).symm p
    let x : U.U i := ⟨y, by
      change y ∈ (U.U i : Set X)
      rw [← k.source i]
      exact (k.chart i).map_target hp⟩
    φ ((k.totalD i x (a j y ((k.baseD i x).symm b))).2)
  else 0

/-- Data from local product horizontal lifts of a holomorphic fiber
bundle. The regularity requirements concern individual weighted local
lifts and their individual holomorphic fiber components. -/
structure ProductLiftData : Prop where
  inverse : ∀ x j, j ∈ ρ.finsupport (f x) →
    ∀ v, df x (a j x v) = v
  smoothLocality : AnalyticResolution.Local (X := TopCat.of X) C.smoothHom
  smoothWeighted : ∀ j, (fun x : (⊤ : Opens X) => (ρ j (f x.val) : ℂ) • a j x.val) ∈
    C.smoothHom.regular ⊤
  holomorphicFiber : ∀ i (x : U.U i) j, j ∈ ρ.finsupport (f x.val) →
    ∀ (b : B) (φ : Module.Dual ℂ V),
      let p := k.chart i x.val
      DifferentiableAt ℂ (fun z => localLiftComponent (k := k) a j i b φ (p.1, z)) p.2

def patchedConnection (H : C.ProductLiftData ρ a) : C.PureConnection := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr (fun x => (k.holomorphic x).continuousAt)
  let n : SmoothConnection (E := E) (B := B) (f := f) C.smoothHom :=
    ⟨RelativePatching.horizontalLift f ρ a H.inverse,
      RelativePatching.weighted_regular f ρ hf H.smoothLocality a H.smoothWeighted⟩
  exact ⟨n,n⟩

theorem gamma_weighted_on_fiber (H : C.ProductLiftData ρ a)
    (i : ι) (x : U.U i) (b : B) (φ : Module.Dual ℂ V) :
    let p := k.chart i x.val
    (fun z => C.gamma (C.patchedConnection ρ a H) i (b, φ) (p.1,z)) =ᶠ[𝓝 p.2]
      fun z => ∑ j ∈ ρ.finsupport (f x.val), (ρ j (f x.val) : ℂ) •
        localLiftComponent (k := k) a j i b φ (p.1,z) := by
  let p := k.chart i x.val
  have hs : x.val ∈ (k.chart i).source := (k.source i).symm ▸ x.property
  have ht : p ∈ (k.chart i).target := (k.chart i).map_source hs
  have hw : ∀ᶠ z in 𝓝 p.2, (p.1,z) ∈ (k.chart i).target :=
    ((hasFDerivAt_prodMk_right (𝕜 := ℂ) p.1 p.2).continuousAt.tendsto
      ((k.chart i).open_target.mem_nhds ht))
  filter_upwards [hw] with z hz
  let y := (k.chart i).symm (p.1,z)
  have hy : y ∈ (U.U i : Set X) := by
    rw [← k.source i]
    exact (k.chart i).map_target hz
  let t : U.U i := ⟨y, hy⟩
  have eq := (k.chart i).right_inv hz
  have hbase := k.adapted i x
  have hyf : f y = f x.val := by
    apply (k.base i).injOn (k.inBase i t) (k.inBase i x)
    rw [← k.adapted i t]
    exact (congrArg Prod.fst eq).trans hbase
  have he := (C.gammaVector_component (C.patchedConnection ρ a H) i t b φ).eq_of_nhds
  change φ (C.gammaVector (C.patchedConnection ρ a H) i b (k.chart i t.val)) =
    C.gamma (C.patchedConnection ρ a H) i (b, φ) (k.chart i t.val) at he
  rw [C.gammaVector_at] at he
  have hz' : k.chart i t.val = (p.1,z) := eq
  rw [hz'] at he
  rw [← he]
  change φ ((k.totalD i t (RelativePatching.weighted f ρ a y ((k.baseD i t).symm b))).2) = _
  unfold RelativePatching.weighted
  change φ ((k.totalD i t ((∑ j ∈ ρ.finsupport (f y), (ρ j (f y) : ℂ) • a j y)
    ((k.baseD i t).symm b))).2) = _
  simp only [hyf]
  erw [LinearMap.sum_apply, map_sum, Prod.snd_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  classical
  unfold localLiftComponent
  erw [LinearMap.smul_apply, map_smul]
  rw [dite_eq_left (show ((k.chart i x.val).1, z) ∈ (k.chart i).target from hz)]
  change φ ((ρ j (f x.val) : ℂ) • (k.totalD i t (a j y ((k.baseD i t).symm b))).2) = _
  rw [map_smul]

/-- Patching these local product lifts gives a genuine relatively
holomorphic pure connection in the adapted calculus. -/
theorem patchedConnection_relative (H : C.ProductLiftData ρ a) :
    C.RelativelyHolomorphic (C.patchedConnection ρ a H) := by
  intro i x idx
  obtain ⟨b, φ⟩ := idx
  let p := k.chart i x.val
  have smooth := RelativePatching.differentiableAt_weighted_fiber ρ (f x.val)
    (fun j z => localLiftComponent (k := k) a j i b φ (p.1,z)) p.2
    (fun j hj => H.holomorphicFiber i x j hj b φ)
  exact smooth.congr_of_eventuallyEq (C.gamma_weighted_on_fiber ρ a H i x b φ)

end NonlinearHodge.PaperGeometry.AdaptedFrames.Calculus
