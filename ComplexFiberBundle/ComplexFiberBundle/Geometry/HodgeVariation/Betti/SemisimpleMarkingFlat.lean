import ComplexFiberBundle.Geometry.HodgeVariation.Betti.SemisimpleMarkingSlice
import ComplexFiberBundle.Geometry.ComplexBundles.UnderlyingRealManifold

/-! # Involutivity of the horizontal distribution in a local marking

Differentiate the vanishing Betti velocities. The two Hessian terms
cancel by symmetry, so the Lie bracket again has zero Betti velocity.
-/

noncomputable section
open Filter VectorField
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

section Stationary

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem bracket_zero_derivative {q : E → V} {x : E} (hq : ContDiffAt ℝ 2 q x)
    {a b : E → E} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (za : ∀ᶠ y in 𝓝 x, fderiv ℝ q y (a y) = 0)
    (zb : ∀ᶠ y in 𝓝 x, fderiv ℝ q y (b y) = 0) :
    fderiv ℝ q x (lieBracket ℝ a b x) = 0 := by
  have hq' := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have zero {c : E → E} (hc : DifferentiableAt ℝ c x)
      (zc : ∀ᶠ y in 𝓝 x, fderiv ℝ q y (c y) = 0) (w : E) :
      fderiv ℝ q x (fderiv ℝ c x w) + fderiv ℝ (fderiv ℝ q) x w (c x) = 0 := by
    have he : (fun y => fderiv ℝ q y (c y)) =ᶠ[𝓝 x] Function.const E 0 := zc
    have hd := (hq'.hasFDerivAt.clm_apply hc.hasFDerivAt).fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_const] at hd
    exact DFunLike.congr_fun hd w
  have h := zero hb zb (a x)
  rw [(hq.isSymmSndFDerivAt (by simp)).eq (a x) (b x)] at h
  rw [lieBracket_eq, map_sub, sub_eq_zero]
  exact add_right_cancel (h.trans (zero ha za (b x)).symm)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [CompleteSpace E]
  [IsManifold 𝓘(ℝ,E) ∞ X]

local notation "I" => 𝓘(ℝ,E)

/-- A smooth function constant to first order along two vector fields
on a neighborhood also has vanishing derivative along their bracket. -/
theorem mlieBracket_stationary {q : X → V} {x : X} (hq : ContMDiffAt I 𝓘(ℝ,V) ∞ q x)
    {a b : (y : X) → TangentSpace I y}
    (ha : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X)) x)
    (hb : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (b y : TangentBundle I X)) x)
    (za : ∀ᶠ y in 𝓝 x, mfderiv I 𝓘(ℝ,V) q y (a y) = 0)
    (zb : ∀ᶠ y in 𝓝 x, mfderiv I 𝓘(ℝ,V) q y (b y) = 0) :
    mfderiv I 𝓘(ℝ,V) q x (mlieBracket I a b x) = 0 := by
  let e := chartAt E x
  let u := e x
  have hu : u ∈ e.target := mem_chart_target E x
  have hx : e.symm u = x := e.left_inv (mem_chart_source E x)
  have smooth : ContMDiffAt I I ∞ e.symm u :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hu
  have he : e.MDifferentiable I I := mdifferentiable_chart x
  have inv (w : E) (hw : w ∈ e.target) : (mfderiv I I e.symm w).IsInvertible :=
    ⟨he.symm.mfderiv hw,rfl⟩
  have hc : Tendsto e.symm (𝓝 u) (𝓝 x) := hx ▸ (e.symm.continuousAt hu).tendsto
  have htwo : 2 ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have diff {c : (y : X) → TangentSpace I y}
      (hd : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (c y : TangentBundle I X)) x) :
      DifferentiableAt ℝ (mpullback I I e.symm c : E → E) u := by
    have h' : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (c y : TangentBundle I X)) (e.symm u) :=
      hx.symm ▸ hd
    have h := h'.mpullback_vectorField smooth (inv u hu) htwo
    exact mdifferentiableAt_iff_differentiableAt.mp
      (((contMDiff_snd_tangentBundle_modelSpace (n := 1) E I).contMDiffAt.mdifferentiableAt one_ne_zero).comp u h)
  have vanishes {c : (y : X) → TangentSpace I y}
      (h : ∀ᶠ y in 𝓝 x, mfderiv I 𝓘(ℝ,V) q y (c y) = 0) :
      ∀ᶠ w in 𝓝 u, fderiv ℝ (q ∘ e.symm) w (mpullback I I e.symm c w) = 0 := by
    have hq' := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hq.of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp))
    filter_upwards [hc.eventually h, hc.eventually hq', e.open_target.mem_nhds hu] with w hz hw hm
    have chain := mfderiv_comp_apply w (hw.mdifferentiableAt one_ne_zero)
      (he.mdifferentiableAt_symm hm) (mpullback I I e.symm c w)
    rw [mfderiv_eq_fderiv] at chain
    have hw' : c (e.symm w) = mfderiv I I e.symm w (mpullback I I e.symm c w) :=
      (inv w hm).inverse_apply_eq.mp rfl
    rw [hw'] at hz
    exact chain.trans hz
  have hqa : ContMDiffAt I 𝓘(ℝ,V) ∞ q (e.symm u) := by rwa [hx]
  have hq' := (contMDiffAt_iff_contDiffAt.mp (hqa.comp u smooth)).of_le htwo
  have h := bracket_zero_derivative hq' (diff ha) (diff hb) (vanishes za) (vanishes zb)
  have ha' : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X)) (e.symm u) := by rwa [hx]
  have hb' : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (b y : TangentBundle I X)) (e.symm u) := by rwa [hx]
  have hn : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by simpa using htwo
  let : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le hn
  have pull := mpullback_mlieBracket ha' hb' smooth hn
  erw [mlieBracket, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin_univ] at pull
  have eq := (inv u hu).inverse_apply_eq.mp pull
  have chain := mfderiv_comp_apply u (hqa.mdifferentiableAt (by simp))
    (he.mdifferentiableAt_symm hu) (show E from lieBracket ℝ (mpullback I I e.symm a : E → E)
      (mpullback I I e.symm b : E → E) u)
  rw [mfderiv_eq_fderiv] at chain
  have h' : mfderiv I 𝓘(ℝ,V) q (e.symm u) (mlieBracket I a b (e.symm u)) = 0 := by
    rw [eq]
    exact chain.symm.trans h
  rwa [hx] at h'

end Stationary

namespace LocalMarking

universe u
variable {S : ComplexManifold.{u}} {D : HiggsMorphisms.Object S} {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (M : LocalMarking D V) {x : D.total.carrier}

local notation "IX" => 𝓘(ℝ,D.total.model)

attribute [local instance] Submersion.underlyingRealManifold

/-- The horizontal distribution defined by a smooth marking is involutive. -/
theorem horizontal_bracket (hx : x ∈ M.chart.source)
    {a b : (y : D.total.carrier) → TangentSpace IX y}
    (ha : MDifferentiableAt IX 𝓘(ℝ,D.total.model).tangent
      (fun y => (a y : TangentBundle IX D.total.carrier)) x)
    (hb : MDifferentiableAt IX 𝓘(ℝ,D.total.model).tangent
      (fun y => (b y : TangentBundle IX D.total.carrier)) x)
    (za : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ M.chart.source, ∃ μ : S.model, (M.lift hy).val μ = a y)
    (zb : ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ M.chart.source, ∃ μ : S.model, (M.lift hy).val μ = b y) :
    ∃ μ : S.model, (M.lift hx).val μ = mlieBracket IX a b x := by
  letI : CompleteSpace D.total.model := FiniteDimensional.complete ℂ D.total.model
  apply (M.stationary_iff hx _).mp
  apply mlieBracket_stationary (M.betti_smooth hx) ha hb
  · filter_upwards [za, M.chart.open_source.mem_nhds hx] with y h hy
    exact (M.stationary_iff hy _).mpr (h hy)
  · filter_upwards [zb, M.chart.open_source.mem_nhds hx] with y h hy
    exact (M.stationary_iff hy _).mpr (h hy)

end LocalMarking

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
