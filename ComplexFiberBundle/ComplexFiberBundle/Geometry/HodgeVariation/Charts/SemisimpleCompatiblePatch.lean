import ComplexFiberBundle.Geometry.HodgeVariation.DeRham.SemisimpleGMBracket
import ComplexFiberBundle.Geometry.Energy.SemisimpleEnergyDescent
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkedVector
import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleTangentComplex

/-! # A fixed smooth Betti chart compared with varying pointwise models

The patch carries an ordinary base coordinate, a constant complex structure
in Betti coordinates, and a smooth potential. Compatibility is expressed on
coordinate functions and their germs. It does not require smoothness of
the reconstructed complex structure, twisting isomorphism or metric.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 3200000

universe u v w

attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}}

structure BettiPatch (D : HiggsMorphisms.Object S) (V : Type v)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  marking : LocalMarking D V
  base : S.carrier → S.model
  J : V →L[ℝ] V
  potential : S.model × V → ℝ

variable {D : HiggsMorphisms.Object S} {x : D.total.carrier}
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IB" => 𝓘(ℝ,S.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => (ModelWithCorners.prod IB IV)

namespace BettiPatch

variable (P : BettiPatch D V) (m : LocalVariation.{u,v} D x)

def point (y : D.total.carrier) : S.model × V := (P.base (D.projection y),P.marking.betti y)

def db (y : D.total.carrier) : D.total.model →L[ℝ] V :=
  mfderiv IX IV P.marking.betti y

structure Matches where
  mem : x ∈ P.marking.chart.source
  base_smooth : ContMDiffAt IB IB ∞ P.base (D.projection x)
  potential_smooth : ContDiffAt ℝ ∞ P.potential (P.point x)
  γ : S.model → S.model
  ψ : V → m.V
  base_germ : chartAt S.model (D.projection x) =ᶠ[𝓝 (D.projection x)] γ ∘ P.base
  base_hol : ContDiffAt ℂ 2 γ (P.base (D.projection x))
  overlap : m.betti =ᶠ[𝓝 x] ψ ∘ P.marking.betti
  smooth : ContDiffAt ℝ 2 ψ (P.marking.betti x)
  hol : ∀ᶠ z in 𝓝 (P.marking.betti x), ∀ v, fderiv ℝ ψ z (P.J v) =
    m.model.AFamily (ψ z) (fderiv ℝ ψ z v)
  energy : P.potential =ᶠ[𝓝 (P.point x)] m.energy ∘ Prod.map γ ψ

namespace Matches

variable {P m} (c : P.Matches m)

theorem deriv (w : D.total.model) :
    m.db w = fderiv ℝ c.ψ (P.marking.betti x) (P.db x w) := by
  have d : DifferentiableAt ℝ c.ψ (P.marking.betti x) :=
    c.smooth.differentiableAt (by norm_num)
  unfold LocalVariation.db db
  rw [c.overlap.mfderiv_eq, mfderiv_comp x d.mdifferentiableAt
    ((P.marking.betti_smooth c.mem).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

theorem base_deriv (μ : S.model) :
    fderiv ℝ c.γ (P.base (D.projection x)) (mfderiv IB IB P.base (D.projection x) μ) = μ := by
  have d : DifferentiableAt ℝ c.γ (P.base (D.projection x)) :=
    (c.base_hol.differentiableAt (by norm_num)).restrictScalars ℝ
  have he := mfderiv_comp_apply (D.projection x) d.mdifferentiableAt
    (c.base_smooth.mdifferentiableAt (by simp)) μ
  rw [c.base_germ.symm.mfderiv_eq (I := IB) (I' := IB), mfderiv_eq_fderiv,
    mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source S.model (D.projection x))] at he
  exact he.symm.trans (tangentCoordChange_self (I := IB) (mem_extChartAt_source (D.projection x)))

include c in
/-- The fiber derivative of the fixed product chart is onto. -/
theorem vertical_surjective : ∀ z : V, ∃ w : NativeVertical D x, P.db x w.val = z := by
  intro z
  let M := P.marking
  have hx := c.mem
  let t := M.chart x
  let v : D.total.model := mfderiv IP IX M.chart.symm t (0,z)
  have he : mfderiv IX IP M.chart x v = (0,z) := by
    have hd := (M.forward x hx).mdifferentiableAt (by simp)
    have hi := (M.inverse _ (M.chart.map_source hx)).mdifferentiableAt (by simp)
    have eq : M.chart ∘ M.chart.symm =ᶠ[𝓝 t] id :=
      M.chart.symm.eventually_left_inverse (M.chart.map_source hx)
    unfold v t
    erw [← mfderiv_comp_apply_of_eq _ hd hi (M.chart.left_inv hx),
      eq.mfderiv_eq (I := IP) (I' := IP),mfderiv_id]
    rfl
  rw [M.derivative_coordinates hx] at he
  have hv : mfderiv IX IB D.projection x v = 0 := congrArg Prod.fst he
  rw [(ChernConnection.mfderiv_real_of_holomorphic (D.projection.holomorphic x)).mfderiv] at hv
  exact ⟨⟨v,hv⟩,congrArg Prod.snd he⟩

theorem fiber_injective : Function.Injective (fderiv ℝ c.ψ (P.marking.betti x)) := by
  intro z t he
  obtain ⟨v,rfl⟩ := c.vertical_surjective z
  obtain ⟨w,rfl⟩ := c.vertical_surjective t
  erw [← c.deriv,← c.deriv,m.db_vertical,m.db_vertical] at he
  rw [m.frame.injective he]

include c in
theorem vertical_A (v : NativeVertical D x) :
    P.db x (m.complexA v).val = P.J (P.db x v.val) := by
  apply c.fiber_injective
  erw [← c.deriv,m.db_vertical,m.frame_complexA,c.hol.self_of_nhds,← c.deriv,m.db_vertical]
  have he : m.betti x = c.ψ (P.marking.betti x) := c.overlap.self_of_nhds
  rw [← he,← m.center,m.model.AFamily_at]

end Matches

end BettiPatch

namespace VariationAtlas

variable {ι : Type w} (a : VariationAtlas.{u,v,w} D ι)

def CompatibleAt (P : BettiPatch D V) (x : D.total.carrier) : Prop :=
  ∃ i, ∃ hx : x ∈ a.domain i, Nonempty (P.Matches (a.chart i x hx))

def SmoothPatches : Prop :=
  ∀ x, ∃ i, ∃ hx : x ∈ a.domain i, ∃ P : BettiPatch D (a.chart i x hx).V,
    ∀ᶠ y in 𝓝 x, a.CompatibleAt P y

theorem compatible_marking (P : BettiPatch D V) (h : a.CompatibleAt P x) :
    a.MarkedAt P.marking x := by
  obtain ⟨i,hi,⟨c⟩⟩ := h
  exact ⟨c.mem,i,hi,c.ψ,c.overlap⟩

theorem locallyMarked (h : a.SmoothPatches) : a.LocallyMarked := by
  intro x
  obtain ⟨i,hi,P,hP⟩ := h x
  exact ⟨i,hi,P.marking,hP.mono fun _ => a.compatible_marking P⟩

theorem compatible_A (P : BettiPatch D V) (h : a.CompatibleAt P x) (v : NativeVertical D x) :
    P.db x ((a.descend x).A v).val = P.J (P.db x v.val) := by
  obtain ⟨i,hi,⟨c⟩⟩ := h
  rw [a.descend_eq i hi]
  exact c.vertical_A v

end VariationAtlas

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
