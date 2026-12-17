import ComplexFiberBundle.Geometry.HodgeVariation.Charts.SemisimpleNativeReconstruction

/-! # Locally constant Betti coordinates of the descended splitting

A smooth product chart is only needed in a neighborhood. Factoring the
individual Betti functions through its second component suffices. We
never differentiate the auxiliary factorization maps.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2600000

universe u v w
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)

theorem LocalVariation.flat_eq_of_factor (m : LocalVariation.{u,v} D x)
    (M : LocalMarking D V) (hx : x ∈ M.chart.source)
    (ψ : V → m.V) (hb : m.betti =ᶠ[𝓝 x] ψ ∘ M.betti) :
    m.flat = M.lift hx := by
  have ht : Tendsto (M.slice x) (𝓝 (D.projection x)) (𝓝 x) :=
    by simpa only [M.slice_through hx] using (M.slice_smooth hx).continuousAt.tendsto
  have he : m.betti ∘ M.slice x =ᶠ[𝓝 (D.projection x)] fun _ => ψ (M.betti x) := by
    filter_upwards [ht.eventually hb,M.slice_stationary hx] with s hs hz
    exact hs.trans (congrArg ψ hz)
  symm
  apply m.stationary_unique
  intro μ
  change mfderiv IX 𝓘(ℝ,m.V) m.betti x ((M.lift hx).val (μ : S.model)) = 0
  have hd := (M.slice_smooth hx).mdifferentiableAt (by simp)
  erw [M.lift_apply hx, ← mfderiv_comp_apply_of_eq _ m.regular hd (M.slice_through hx),
    he.mfderiv_eq (I := IB) (I' := 𝓘(ℝ,m.V)), mfderiv_const]
  rfl

namespace VariationAtlas

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι)

/-- Betti coordinates on a neighborhood are functions of a single
marking there. This is a condition on functions, before differentiation. -/
def MarkedAt (M : LocalMarking D V) (x : D.total.carrier) : Prop :=
  x ∈ M.chart.source ∧ ∃ i, ∃ hx : x ∈ a.domain i, ∃ ψ : V → (a.chart i x hx).V,
    (a.chart i x hx).betti =ᶠ[𝓝 x] ψ ∘ M.betti

def LocallyMarked : Prop :=
  ∀ x, ∃ i, ∃ hx : x ∈ a.domain i, ∃ M : LocalMarking D (a.chart i x hx).V,
    ∀ᶠ y in 𝓝 x, a.MarkedAt M y

theorem gm_of_markedAt (M : LocalMarking D V) (h : a.MarkedAt M x) :
    (a.descend x).gm = M.lift h.1 := by
  obtain ⟨i,hx,ψ,hb⟩ := h.2
  rw [a.descend_eq i hx]
  exact (a.chart i x hx).flat_eq_of_factor M h.1 ψ hb

/-- The local leaves are precisely the slices of constant Betti coordinate. -/
theorem gm_horizontal_iff (M : LocalMarking D V) (h : a.MarkedAt M x)
    (w : D.total.model) :
    (∃ μ, (a.descend x).gm.val μ = w) ↔ mfderiv IX 𝓘(ℝ,V) M.betti x w = 0 := by
  rw [a.gm_of_markedAt M h]
  exact (M.stationary_iff h.1 w).symm

theorem gm_slice_derivative (M : LocalMarking D V) (h : a.MarkedAt M x)
    (μ : S.model) :
    (a.descend x).gm.val μ = mfderiv IB IX (M.slice x) (D.projection x) μ := by
  rw [a.gm_of_markedAt M h]
  exact M.lift_apply h.1 μ

theorem gm_local_lift (M : LocalMarking D V) (hm : ∀ᶠ y in 𝓝 x, a.MarkedAt M y) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ M.chart.source, (a.descend y).gm = M.lift hy :=
  hm.mono fun _ h => ⟨h.1,a.gm_of_markedAt M h⟩

/-- Each horizontal lift is locally the derivative of a smooth section
through the prescribed point, and the whole section is horizontal. -/
theorem exists_horizontal_section (h : a.LocallyMarked) (x : D.total.carrier) :
    ∃ σ : S.carrier → D.total.carrier, σ (D.projection x) = x ∧
      ∀ᶠ s in 𝓝 (D.projection x), D.projection (σ s) = s ∧
      ContMDiffAt IB IX ∞ σ s ∧
      ∀ μ : S.model, mfderiv IB IX σ s μ = (a.descend (σ s)).gm.val μ := by
  obtain ⟨i,hi,M,hm⟩ := h x
  have hx := hm.self_of_nhds.1
  have ht : Tendsto (M.slice x) (𝓝 (D.projection x)) (𝓝 x) :=
    by simpa only [M.slice_through hx] using (M.slice_smooth hx).continuousAt.tendsto
  refine ⟨M.slice x,M.slice_through hx,?_⟩
  filter_upwards [M.slice_properties hx,ht.eventually hm] with s hs hM
  have hσ : M.slice (M.slice x s) = M.slice x := by
    exact funext fun t => congrArg (fun b => M.chart.symm (t,b)) hs.2.2
  have smooth := M.slice_smooth hM.1
  rw [hs.2.1,hσ] at smooth
  refine ⟨hs.2.1,smooth,fun μ => ?_⟩
  have d := a.gm_slice_derivative M hM μ
  rw [hs.2.1,hσ] at d
  exact d.symm

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
