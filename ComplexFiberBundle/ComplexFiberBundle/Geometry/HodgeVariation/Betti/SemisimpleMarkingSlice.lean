import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleLocalVariation
import ComplexFiberBundle.Geometry.ChernConnections.ChernManifoldTransition

/-! # The horizontal slice in a local Betti product

A marking only has to be a smooth product chart on its open source. The
slice through a point keeps the Betti coordinate fixed, and its derivative
lifts the base tangent to the kernel of the Betti differential.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 1600000

universe u
variable {S : ComplexManifold.{u}}

/-- A smooth local product over the base with the second factor in
real Betti coordinates. Neither factor has to be covered globally. -/
structure LocalMarking (D : HiggsMorphisms.Object S) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  chart : OpenPartialHomeomorph D.total.carrier (S.carrier × V)
  forward (x) : x ∈ chart.source → ContMDiffAt 𝓘(ℝ,D.total.model)
    (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,V)) ∞ chart x
  inverse (p) : p ∈ chart.target → ContMDiffAt
    (ModelWithCorners.prod 𝓘(ℝ,S.model) 𝓘(ℝ,V)) 𝓘(ℝ,D.total.model) ∞ chart.symm p
  over (x) : x ∈ chart.source → (chart x).1 = D.projection x

namespace LocalMarking

variable {D : HiggsMorphisms.Object S} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (M : LocalMarking D V) {x : D.total.carrier} (hx : x ∈ M.chart.source)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => ModelWithCorners.prod IB IV

def betti (z : D.total.carrier) : V := (M.chart z).2

def slice (z : D.total.carrier) (s : S.carrier) : D.total.carrier :=
  M.chart.symm (s,M.betti z)

include hx

theorem betti_smooth : ContMDiffAt IX IV ∞ M.betti x :=
  contMDiffAt_snd.comp x (M.forward x hx)

theorem slice_mem : (D.projection x,M.betti x) ∈ M.chart.target := by
  rw [← M.over x hx]
  exact M.chart.map_source hx

theorem slice_through : M.slice x (D.projection x) = x := by
  unfold slice betti
  rw [← M.over x hx, Prod.mk.eta, M.chart.left_inv hx]

theorem slice_smooth : ContMDiffAt IB IX ∞ (M.slice x) (D.projection x) :=
  (M.inverse _ (M.slice_mem hx)).comp (f := fun s => (s,M.betti x)) (D.projection x)
    (contMDiffAt_id.prodMk contMDiffAt_const)

theorem slice_properties :
    ∀ᶠ s in 𝓝 (D.projection x), M.slice x s ∈ M.chart.source ∧
      D.projection (M.slice x s) = s ∧ M.betti (M.slice x s) = M.betti x := by
  have hn : ContinuousAt (fun s : S.carrier => (s,M.betti x)) (D.projection x) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hn (M.chart.open_target.mem_nhds (M.slice_mem hx))] with s hs
  have h : M.slice x s ∈ M.chart.source := M.chart.map_target hs
  have he : M.chart (M.slice x s) = (s,M.betti x) := M.chart.right_inv hs
  exact ⟨h,(M.over _ h).symm.trans (congrArg Prod.fst he),by unfold betti; rw [he]; rfl⟩

theorem slice_projects : D.projection ∘ M.slice x =ᶠ[𝓝 (D.projection x)] id :=
  (M.slice_properties hx).mono fun _ h => h.2.1

theorem slice_stationary :
    M.betti ∘ M.slice x =ᶠ[𝓝 (D.projection x)] fun _ => M.betti x :=
  (M.slice_properties hx).mono fun _ h => h.2.2

/-- On the underlying real tangent spaces, the slice differential is
a right inverse of the derivative of the actual projection. -/
theorem slice_derivative_projects (μ : S.model) :
    mfderiv IX IB D.projection x (mfderiv IB IX (M.slice x) (D.projection x) μ) = μ := by
  have hd := (M.slice_smooth hx).mdifferentiableAt (by simp)
  have hf := ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)
  erw [← mfderiv_comp_apply_of_eq (D.projection x) hf.mdifferentiableAt hd (M.slice_through hx),
    (M.slice_projects hx).mfderiv_eq (I := IB) (I' := IB), mfderiv_id]
  rfl

/-- The real splitting of the Dolbeault tangent sequence induced by
differentiating the local slice. -/
def lift : NativeLift D x := by
  let L : S.model →L[ℝ] D.total.model := mfderiv IB IX (M.slice x) (D.projection x)
  refine ⟨L.toLinearMap,fun μ => ?_⟩
  have h := M.slice_derivative_projects hx μ
  rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)).mfderiv] at h
  exact h

theorem lift_apply (μ : S.model) :
    (M.lift hx).val μ = mfderiv IB IX (M.slice x) (D.projection x) μ := rfl

/-- Every lifted vector leaves the marked Betti point stationary. -/
theorem stationary (μ : S.model) :
    mfderiv IX IV M.betti x ((M.lift hx).val μ) = 0 := by
  have hd := (M.slice_smooth hx).mdifferentiableAt (by simp)
  have hb := (M.betti_smooth hx).mdifferentiableAt (by simp)
  erw [M.lift_apply hx, ← mfderiv_comp_apply_of_eq _ hb hd (M.slice_through hx),
    (M.slice_stationary hx).mfderiv_eq (I := IB) (I' := IV), mfderiv_const]
  rfl

theorem stationary_of_germ {b : D.total.carrier → V} (hb : b =ᶠ[𝓝 x] M.betti) (μ : S.model) :
    mfderiv IX IV b x ((M.lift hx).val μ) = 0 := by
  rw [hb.mfderiv_eq (I := IX) (I' := IV)]
  exact M.stationary hx μ

/-- The marking differential in terms of its two coordinate functions. -/
theorem derivative_coordinates (w : D.total.model) :
    mfderiv IX IP M.chart x w =
      (mfderiv IX IB D.projection x w, mfderiv IX IV M.betti x w) := by
  have hd := (M.forward x hx).mdifferentiableAt (by simp)
  have eq : Prod.fst ∘ M.chart =ᶠ[𝓝 x] D.projection := by
    filter_upwards [M.chart.open_source.mem_nhds hx] with z hz
    exact M.over z hz
  apply Prod.ext
  · have h := mfderiv_comp_apply x mdifferentiableAt_fst hd w
    rw [eq.mfderiv_eq (I := IX) (I' := IB), mfderiv_fst] at h
    exact h.symm
  · have h := mfderiv_comp_apply x mdifferentiableAt_snd hd w
    rw [mfderiv_snd] at h
    exact h.symm

theorem derivative_injective : Function.Injective (mfderiv IX IP M.chart x) := by
  have hd := (M.forward x hx).mdifferentiableAt (by simp)
  have hi := (M.inverse _ (M.chart.map_source hx)).mdifferentiableAt (by simp)
  have eq : M.chart.symm ∘ M.chart =ᶠ[𝓝 x] id := M.chart.eventually_left_inverse hx
  have inv (w : D.total.model) :
      mfderiv IP IX M.chart.symm (M.chart x) (mfderiv IX IP M.chart x w) = w := by
    erw [← mfderiv_comp_apply x hi hd, eq.mfderiv_eq (I := IX) (I' := IX), mfderiv_id]
    rfl
  intro u v huv
  exact (inv u).symm.trans ((congrArg _ huv).trans (inv v))

/-- Horizontal vectors are precisely those with zero Betti differential. -/
theorem stationary_iff (w : D.total.model) :
    mfderiv IX IV M.betti x w = 0 ↔ ∃ μ : S.model, (M.lift hx).val μ = w := by
  constructor
  · intro h
    let μ : S.model := mfderiv IX IB D.projection x w
    refine ⟨μ, M.derivative_injective hx ?_⟩
    erw [M.derivative_coordinates hx, M.derivative_coordinates hx, M.stationary hx, h,
      M.lift_apply hx, M.slice_derivative_projects hx]
  · rintro ⟨μ,rfl⟩
    exact M.stationary hx μ

end LocalMarking

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
