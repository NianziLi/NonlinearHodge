import ComplexFiberBundle.Geometry.HodgeVariation.Dolbeault.SemisimpleClosedAB
import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleBettiSlice

/-! # Closedness of the Dolbeault fundamental form on every fiber

The Betti charts supply the second constant-complex-structure calculation.
Together the two rotations establish closedness of all three forms.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas

open RelativeSymplectic

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 850000

universe u v w
attribute [local instance] Submersion.underlyingRealManifold

variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S}
  {x : D.total.carrier} {ι : Type w} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (a : VariationAtlas.{u,v,w} D ι) (h : a.SmoothPatches)

local notation "IX" => 𝓘(ℝ,D.total.model)
local notation "IV" => 𝓘(ℝ,V)
local notation "IU" => 𝓘(ℝ,U)

theorem patch_J_square (P : BettiPatch D V) (hc : a.CompatibleAt P x) (z : V) :
    P.J (P.J z) = -z := by
  obtain ⟨i,hi,⟨c⟩⟩ := hc
  obtain ⟨v,rfl⟩ := c.vertical_surjective z
  rw [← c.vertical_A,← c.vertical_A]
  have e := (a.chart i x hi).laws.tangent.A_square v
  change (a.chart i x hi).complexA ((a.chart i x hi).complexA v) = -v at e
  rw [e,Submodule.coe_neg]
  exact map_neg (P.db x) (v.val : D.total.model)

include h

theorem formB_closed_chart (P : BettiPatch D V) (hP : ∀ᶠ y in 𝓝 x, a.CompatibleAt P y) :
    ClosedAlong D a.formB (P.fiberA x) (P.marking.betti x) := by
  have hx := (a.compatible_marking P hP.self_of_nhds).1
  have loc := P.fiberA_local hx
  have ht : Tendsto (P.fiberA x) (𝓝 (P.marking.betti x)) (𝓝 x) := by
    simpa only [P.fiberA_through hx] using loc.self_of_nhds.1.continuousAt.tendsto
  have fixed : ∀ᶠ z in 𝓝 (P.marking.betti x), D.projection (P.fiberA x z) =
      D.projection (P.fiberA x (P.marking.betti x)) := by
    rw [P.fiberA_through hx]
    exact loc.mono fun _ hz => hz.2.1
  have hc := a.formAB_closed h loc.self_of_nhds.1 fixed
  apply hc.rotate P.J (a.patch_J_square P hP.self_of_nhds) a.formAB_skew a.formB_skew
  filter_upwards [loc,eventually_eventually_nhds.mpr loc,ht.eventually hP] with z hz near compat
  intro u v
  let y := P.fiberA x z
  let d := mfderiv IV IX (P.fiberA x) z
  have vert (b : V) : d b ∈ NativeVertical D y :=
    fiber_deriv_vertical hz.1 (s := D.projection x) (near.mono fun _ l => l.2.1) b
  let t (b : V) : NativeVertical D y := ⟨d b,vert b⟩
  have inter : t (P.J u) = (a.descend y).A (t u) := by
    apply P.db_injective (a.compatible_marking P compat).1
    rw [a.compatible_A P compat]
    exact (hz.2.2 (P.J u)).trans (congrArg P.J (hz.2.2 u)).symm
  change a.formB y (t u).val (t v).val = a.formAB y (t (P.J u)).val (t v).val
  rw [inter]
  exact a.rotate_A (t u) (t v)

theorem formB_closed {f : U → D.total.carrier} {t : U}
    (hf : ContMDiffAt IU IX ∞ f t) (over : ∀ᶠ y in 𝓝 t, D.projection (f y) = D.projection (f t)) :
    ClosedAlong D a.formB f t := by
  obtain ⟨i,hi,P,hP⟩ := h (f t)
  have hx := (a.compatible_marking P hP.self_of_nhds).1
  have fac : f =ᶠ[𝓝 t] P.fiberA (f t) ∘ (P.marking.betti ∘ f) := by
    filter_upwards [over,hf.continuousAt.eventually (P.fiberA_back hx)] with y hy hback
    exact (hback hy).symm
  have hg := contMDiffAt_iff_contDiffAt.mp ((P.marking.betti_smooth hx).comp t hf)
  exact ClosedAlong.of_factor (D := D) (Ω := a.formB) (f := f) (t := t)
    (σ := P.fiberA (f t)) (g := P.marking.betti ∘ f) a.formB_skew fac hg
    (P.fiberA_local hx).self_of_nhds.1 (a.formB_closed_chart h P hP)

theorem fiber_forms_closed {f : U → D.total.carrier} {t : U}
    (hf : ContMDiffAt IU IX ∞ f t) (over : ∀ᶠ y in 𝓝 t, D.projection (f y) = D.projection (f t)) :
    ClosedAlong D a.energyForm f t ∧ ClosedAlong D a.formB f t ∧ ClosedAlong D a.formAB f t :=
  ⟨a.energyPullback_closed h hf,a.formB_closed h hf over,a.formAB_closed h hf over⟩

end NonlinearHodge.PaperGeometry.SemisimpleEnergy.VariationAtlas
