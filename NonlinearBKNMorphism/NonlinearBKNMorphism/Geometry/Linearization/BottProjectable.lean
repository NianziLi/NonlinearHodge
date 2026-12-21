import NonlinearBKNMorphism.Geometry.Linearization.BottRestriction
import NonlinearBKNMorphism.Geometry.Subfibrations.BottBracket

/-!
# Lie bracket formula for the real pullback connection

For a projectable horizontal lift and a vertical extension along the
section, the actual bracket is vertical and computes the pullback
derivative, even when the ambient connection has nonzero curvature.
-/

noncomputable section
open Filter VectorField
open scoped Manifold Topology ContDiff
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NonlinearBKNMorphism.Sections NonlinearBKNMorphism.Coupling.Global
open NonlinearBKNMorphism.Graphs.Hamiltonian

namespace NonlinearBKNMorphism.Linearization.RealChart

set_option maxHeartbeats 1000000

universe u v w
variable {B V : Type u} {X : Type v} {S : Type w}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace X] [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
    [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℝ, B) ∞ S]
    {f : X → S}

local notation "E" => B × V
local notation "IX" => 𝓘(ℝ,B × V)
local notation "IB" => 𝓘(ℝ,B)
local notation "IV" => 𝓘(ℝ,V)

namespace Bott

omit [FiniteDimensional ℝ B] [FiniteDimensional ℝ V] in
/-- Bracket of the horizontal lift of a variable base field with a
vertical field prescribed only along the section. -/
theorem graph_bracket {Γ : E → B →L[ℝ] V} {U A : B → V} {t : B}
    {v : B → B} {W : E → E}
    (hΓ : DifferentiableAt ℝ Γ (t,U t)) (hu : DifferentiableAt ℝ U t)
    (h : fderiv ℝ U t = Γ (t,U t)) (hv : DifferentiableAt ℝ v t)
    (hW : DifferentiableAt ℝ W (t,U t)) (hw : ∀ᶠ r in 𝓝 t, W (r,U r) = (0,A r)) :
    lieBracket ℝ (fun p => (v p.1,Γ p (v p.1))) W (t,U t) =
      (0,fderiv ℝ A t (v t) - fderiv ℝ Γ (t,U t) (0,A t) (v t)) := by
  let φ (s : B) := (s,U s)
  let R (p : E) := (v p.1,Γ p (v p.1))
  have hg := (hasFDerivAt_id t).prodMk hu.hasFDerivAt
  have e : fderiv ℝ φ t (v t) = R (φ t) := by
    rw [show fderiv ℝ φ t = _ from hg.fderiv]
    change (v t,fderiv ℝ U t (v t)) = _
    rw [h]
  have hh := Subfibrations.Bott.along_restriction (U := φ) (Y := R) (w := v t)
    (Z := W) hg.differentiableAt e hW
  have ew : W ∘ φ =ᶠ[𝓝 t] fun s => (0,A s) := hw
  have d : DifferentiableAt ℝ A t := by
    have ha := (hW.comp t hg.differentiableAt).congr_of_eventuallyEq ew.symm
    exact ha.snd
  have d₁ := (hasFDerivAt_const (0 : B) t).prodMk d.hasFDerivAt
  have d₂ := hv.hasFDerivAt.comp (t,U t) (f := Prod.fst) hasFDerivAt_fst
  have d₃ := d₂.prodMk (hΓ.hasFDerivAt.clm_apply d₂)
  refine hh.symm.trans ?_
  unfold Subfibrations.Bott.along
  rw [ew.fderiv_eq,ew.eq_of_nhds]
  change fderiv ℝ (fun s => ((0 : B),A s)) t (v t) -
      fderiv ℝ R (t,U t) (0,A t) = _
  rw [d₁.fderiv,show fderiv ℝ R (t,U t) = _ from d₃.fderiv]
  simp

end Bott

open private formula from NonlinearBKNMorphism.Geometry.Linearization.RealLaws

variable (u : SmoothSection B V f) (H : RealConnection B V f)
    (v : (s : S) → TangentSpace 𝓘(ℝ,B) s)
    {s : S} {σ : ∀ t, verticalSpace B V f (u.map t)}
    {Z W : (x : X) → TangentSpace 𝓘(ℝ,B × V) x}

/-- Projectable horizontal lift. -/
def projectedLift (x : X) : TangentSpace IX x := H.lift x (v (f x))

namespace Patch
variable (C : Patch B V f)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ B] [IsManifold IX ∞ X] in
theorem base_field_smooth (hs : s ∈ C.d.source)
    (hv : ContMDiffAt IB (ModelWithCorners.tangent IB) ∞
      (fun t => (⟨t,v t⟩ : TangentBundle IB S)) s) :
    ContDiffAt ℝ ∞ (fun b => D B B C.d (C.d.symm b) (v (C.d.symm b))) (C.d s) := by
  have hi := C.base_inverse.contMDiffAt (C.d.open_target.mem_nhds (C.d.map_source hs))
  have r : ContMDiffAt IB (ModelWithCorners.tangent IB) ∞
      (fun t => (⟨t,v t⟩ : TangentBundle IB S)) (C.d.symm (C.d s)) := by rwa [C.d.left_inv hs]
  have he := C.base_forward.contMDiffAt
    (C.d.open_source.mem_nhds (C.d.map_target (C.d.map_source hs)))
  have d := he.contMDiffAt_tangentMap (X := ⟨C.d.symm (C.d s),v (C.d.symm (C.d s))⟩)
    (m := ∞) (by simp)
  have h := d.comp (C.d s) (r.comp (C.d s) hi)
  apply contMDiffAt_iff_contDiffAt.mp
  simpa only [trivializationAt_model_space_apply] using! (Bundle.contMDiffAt_totalSpace_iff.mp h).2

end Patch

/-- The bracket itself is vertical and equals the pullback connection,
regardless of whether the ambient horizontal distribution is flat. -/
theorem horizontal_bracket (hf : IsFlat u H)
    (hv : ContMDiffAt IB (ModelWithCorners.tangent IB) ∞
      (fun t => (⟨t,v t⟩ : TangentBundle IB S)) s)
    (hW : RegularFieldAt W (u.map s)) (hw : ∀ᶠ t in 𝓝 s, W (u.map t) = (σ t).val) :
    mlieBracket IX (projectedLift H v) W (u.map s) = (derivative u H σ s (v s)).val := by
  let C := (realCore u H).indexAt s
  have hs : u.map s ∈ C.c.source := (realCore u H).mem_baseSet_at s
  let Γ := localLift H C.coords
  let U := localSection u C.coords
  let A := C.components u σ
  let a (r : B) := D B B C.d (C.d.symm r) (v (C.d.symm r))
  let R (p : E) := (a p.1, Γ p (a p.1))
  have hi := C.in_base u hs
  have ha : ContDiffAt ℝ ∞ a (C.d s) := C.base_field_smooth v hi hv
  have h₀ : (C.c (u.map s)).1 = C.d s := by rw [C.projects _ hs,u.right]
  have h₁ : ContDiffAt ℝ ∞ (a ∘ Prod.fst) (C.c (u.map s)) :=
    ContDiffAt.comp _ (show ContDiffAt ℝ ∞ a (C.c (u.map s)).1 from h₀.symm ▸ ha) contDiffAt_fst
  have hΓ := C.smooth_lift H (C.c.map_source hs)
  have hr : ContDiffAt ℝ ∞ R (C.c (u.map s)) := h₁.prodMk (hΓ.clm_apply h₁)
  have hp : mpullback IX IX C.c R =ᶠ[𝓝 (u.map s)] projectedLift H v := by
    apply Filter.EventuallyEq.trans _ (C.coordField_pull hs (projectedLift H v))
    filter_upwards [C.c.open_source.eventually_mem hs] with x hx
    change (D E E C.c x).inverse (R (C.c x)) = (D E E C.c x).inverse (C.coordField _ (C.c x))
    apply congrArg
    have h : a (C.c x).1 = D B B C.d (f x) (v (f x)) := by
      unfold a
      rw [C.projects _ hx,C.d.left_inv (C.maps _ hx)]
    rw [C.coordField_at hx]
    change R (C.c x) = D E E C.c x (H.lift x (v (f x)))
    erw [C.axis H hx]
    unfold R
    rw [h]
  have hW' := C.coordField_smooth hs hW
  have br := C.push_bracket hs hr hW' hp (C.coordField_pull hs W)
  have eq : ∀ᶠ t in 𝓝 (C.d s), C.coordField W (t,U t) = (0,A t) := by
    have e : ∀ᶠ r in 𝓝 (C.d.symm (C.d s)), W (u.map r) = (σ r).val := by
      rwa [C.d.left_inv hi]
    filter_upwards [C.graph_near u hs,(C.d.continuousAt_symm (C.d.map_source hi)).eventually e]
      with t ht ht'
    obtain ⟨hm,hd⟩ := ht
    have he : (t,U t) = C.c (u.map (C.d.symm t)) := by
      have h := C.point u hm
      rw [hd] at h
      exact h
    rw [he,C.coordField_at hm,ht']
    exact C.vertical_read H hm (σ (C.d.symm t))
  have he : (C.d s,U (C.d s)) = C.c (u.map s) := C.point u hs
  have hh := Bott.graph_bracket (W := C.coordField W) (Γ := Γ) (U := U) (t := C.d s)
    (by rw [he]; exact hΓ.differentiableAt (by simp))
    ((smooth_localSection (C.chart u hs)).differentiableAt two_ne_zero)
    (local_horizontal hf (C.chart u hs)) (ha.differentiableAt (by simp))
    (by rw [he]; exact hW'.differentiableAt (by simp)) eq
  rw [he,show a (C.d s) = C.velocity s (v s) by unfold a; rw [C.d.left_inv hi]] at hh
  have d : C.frame H hs (derivative u H σ s (v s)) = C.localDerivative u H σ s (v s) :=
    (C.frame H hs).apply_symm_apply _
  have hd := C.vertical_read H hs (derivative u H σ s (v s))
  change _ = (0,C.frame H hs (derivative u H σ s (v s))) at hd
  erw [d,formula u H σ C hs] at hd
  have h := (br.trans hh).trans hd.symm
  exact (Function.LeftInverse.injective (C.back_forward hs)) h

/-- The ordinary bracket formula descends to the stated Bott quotient. -/
theorem bott_lift (hf : IsFlat u H)
    (hv : ContMDiffAt IB (ModelWithCorners.tangent IB) ∞
      (fun t => (⟨t,v t⟩ : TangentBundle IB S)) s)
    (hW : RegularFieldAt W (u.map s)) (hw : ∀ᶠ t in 𝓝 s, W (u.map t) = (σ t).val) :
    normalEquiv H (u.map s) (bottClass H (projectedLift H v) W (u.map s)) =
      derivative u H σ s (v s) := by
  rw [bottClass,horizontal_bracket u H v hf hv hW hw,normalEquiv_apply,verticalProjection_vertical]

end NonlinearBKNMorphism.Linearization.RealChart
