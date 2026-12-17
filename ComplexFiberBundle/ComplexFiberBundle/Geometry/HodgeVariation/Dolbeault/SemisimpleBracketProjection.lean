import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-! # Projection of Lie brackets along a smooth map

In coordinates the two differentiated projection laws have the same
Hessian term. Subtraction eliminates it, with no invertibility condition
on the projection.
-/

noncomputable section

open Filter VectorField
open scoped Manifold ContDiff Topology

namespace NonlinearHodge.PaperGeometry.SemisimpleEnergy

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 250000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem project_bracket_in_coordinates {q : E → F} {x : E} (hq : ContDiffAt ℝ 2 q x)
    {a b : E → E} {u v : F → F} (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x)
    (hu : DifferentiableAt ℝ u (q x)) (hv : DifferentiableAt ℝ v (q x))
    (ra : ∀ᶠ y in 𝓝 x, fderiv ℝ q y (a y) = u (q y))
    (rb : ∀ᶠ y in 𝓝 x, fderiv ℝ q y (b y) = v (q y)) :
    fderiv ℝ q x (lieBracket ℝ a b x) = lieBracket ℝ u v (q x) := by
  have hq' := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have deriv {c : E → E} {w : F → F} (hc : DifferentiableAt ℝ c x)
      (hw : DifferentiableAt ℝ w (q x)) (r : ∀ᶠ y in 𝓝 x, fderiv ℝ q y (c y) = w (q y)) (z : E) :
      fderiv ℝ q x (fderiv ℝ c x z) + fderiv ℝ (fderiv ℝ q) x z (c x) =
        fderiv ℝ w (q x) (fderiv ℝ q x z) := by
    have he : (fun y => fderiv ℝ q y (c y)) =ᶠ[𝓝 x] w ∘ q := r
    have hd := (hq'.hasFDerivAt.clm_apply hc.hasFDerivAt).fderiv.symm.trans (he.fderiv_eq (𝕜 := ℝ))
    rw [fderiv_comp x hw (hq.differentiableAt (by norm_num))] at hd
    exact DFunLike.congr_fun hd z
  have h := deriv hb hv rb (a x)
  have h' := deriv ha hu ra (b x)
  rw [ra.self_of_nhds, (hq.isSymmSndFDerivAt (by simp)).eq (a x) (b x)] at h
  rw [rb.self_of_nhds] at h'
  simp only [lieBracket_eq, map_sub, ← h, ← h', add_sub_add_right_eq_sub]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]
local notation "I" => 𝓘(ℝ,E)
local notation "J" => 𝓘(ℝ,F)

private def coords (e : OpenPartialHomeomorph X E) (a : (y : X) → TangentSpace I y) : E → E :=
  mpullback I I e.symm a

omit [IsManifold I ∞ X] in
private theorem coords_at {e : OpenPartialHomeomorph X E} (he : e.MDifferentiable I I)
    (a : (y : X) → TangentSpace I y) {x : X} (hx : x ∈ e.source) :
    coords e a (e x) = mfderiv I I e x (a x) := by
  have inv : (mfderiv I I e.symm (e x)).IsInvertible :=
    ⟨he.symm.mfderiv (e.map_source hx), rfl⟩
  apply inv.inverse_apply_eq.mpr
  rw [e.left_inv hx]
  exact (DFunLike.congr_fun (he.symm_comp_deriv hx) (a x)).symm

variable [CompleteSpace E]

private theorem coords_diff {x : X} {a : (y : X) → TangentSpace I y}
    (ha : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X)) x) :
    DifferentiableAt ℝ (coords (chartAt E x) a) (chartAt E x x) := by
  let e := chartAt E x
  have hu : e x ∈ e.target := mem_chart_target E x
  have smooth : ContMDiffAt I I ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hu
  have he : e.MDifferentiable I I := mdifferentiable_chart x
  have inv : (mfderiv I I e.symm (e x)).IsInvertible := ⟨he.symm.mfderiv hu,rfl⟩
  have ha' : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X))
      (e.symm (e x)) := by rwa [e.left_inv (mem_chart_source E x)]
  have h := ha'.mpullback_vectorField smooth inv
    (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
  exact mdifferentiableAt_iff_differentiableAt.mp
    (((contMDiff_snd_tangentBundle_modelSpace (n := 1) E I).contMDiffAt.mdifferentiableAt one_ne_zero).comp _ h)

private theorem coords_bracket {x : X} {a b : (y : X) → TangentSpace I y}
    (ha : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X)) x)
    (hb : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (b y : TangentBundle I X)) x) :
    let e := chartAt E x
    lieBracket ℝ (coords e a) (coords e b) (e x) = coords e (mlieBracket I a b) (e x) := by
  intro e
  have smooth : ContMDiffAt I I ∞ e.symm (e x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x)
  have ha' : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X))
      (e.symm (e x)) := by rwa [e.left_inv (mem_chart_source E x)]
  have hb' : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (b y : TangentBundle I X))
      (e.symm (e x)) := by rwa [e.left_inv (mem_chart_source E x)]
  have hn : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by simp
  let : IsManifold I (minSmoothness ℝ 2) X := IsManifold.of_le hn
  have h := mpullback_mlieBracket ha' hb' smooth hn
  rw [mlieBracket, mlieBracketWithin_eq_lieBracketWithin] at h
  rw [← lieBracketWithin_univ]
  exact h.symm

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [CompleteSpace F]

/-- The bracket of two locally projectable vector fields projects to the
bracket of their projections. The map itself need only be C² at the point. -/
theorem mlieBracket_projection {f : X → Y} {x : X} (hf : ContMDiffAt I J 2 f x)
    {a b : (y : X) → TangentSpace I y} {u v : (z : Y) → TangentSpace J z}
    (ha : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (a y : TangentBundle I X)) x)
    (hb : MDifferentiableAt I 𝓘(ℝ,E).tangent (fun y => (b y : TangentBundle I X)) x)
    (hu : MDifferentiableAt J 𝓘(ℝ,F).tangent (fun z => (u z : TangentBundle J Y)) (f x))
    (hv : MDifferentiableAt J 𝓘(ℝ,F).tangent (fun z => (v z : TangentBundle J Y)) (f x))
    (ra : ∀ᶠ y in 𝓝 x, mfderiv I J f y (a y) = u (f y))
    (rb : ∀ᶠ y in 𝓝 x, mfderiv I J f y (b y) = v (f y)) :
    mfderiv I J f x (mlieBracket I a b x) = mlieBracket J u v (f x) := by
  let e := chartAt E x
  let g := chartAt F (f x)
  let q : E → F := g ∘ (f ∘ e.symm)
  have he : e.MDifferentiable I I := mdifferentiable_chart x
  have hg : g.MDifferentiable J J := mdifferentiable_chart (f x)
  have hx : e.symm (e x) = x := e.left_inv (mem_chart_source E x)
  have hy : f x ∈ g.source := mem_chart_source F (f x)
  have hq : q (e x) = g (f x) := by simp only [q, Function.comp_apply, hx]
  have smooth : ContDiffAt ℝ 2 q (e x) := by
    have es : ContMDiffAt I I 2 e.symm (e x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E x)
    have gs : ContMDiffAt J J 2 g ((f ∘ e.symm) (e x)) := by
      rw [Function.comp_apply, hx]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (f x)) hy
    have fs : ContMDiffAt I J 2 f (e.symm (e x)) := by rwa [hx]
    exact contMDiffAt_iff_contDiffAt.mp (gs.comp _ (fs.comp _ es))
  have deriv (c : (y : X) → TangentSpace I y) (z : E) (hz : z ∈ e.target)
      (df : MDifferentiableAt I J f (e.symm z)) (hgz : f (e.symm z) ∈ g.source) :
      fderiv ℝ q z (coords e c z) =
        mfderiv J J g (f (e.symm z)) (mfderiv I J f (e.symm z) (c (e.symm z))) := by
    have inv : (mfderiv I I e.symm z).IsInvertible := ⟨he.symm.mfderiv hz, rfl⟩
    have hc : c (e.symm z) = mfderiv I I e.symm z (mpullback I I e.symm c z) :=
      inv.inverse_apply_eq.mp rfl
    have chain := mfderiv_comp_apply z (hg.mdifferentiableAt hgz)
      (df.comp z (he.mdifferentiableAt_symm hz)) (mpullback I I e.symm c z)
    rw [mfderiv_comp_apply z df (he.mdifferentiableAt_symm hz), ← hc] at chain
    rw [mfderiv_eq_fderiv] at chain
    exact chain
  have related {c : (y : X) → TangentSpace I y} {w : (z : Y) → TangentSpace J z}
      (r : ∀ᶠ y in 𝓝 x, mfderiv I J f y (c y) = w (f y)) :
      ∀ᶠ z in 𝓝 (e x), fderiv ℝ q z (coords e c z) = coords g w (q z) := by
    have t := (e.symm.continuousAt (show e x ∈ e.target from mem_chart_target E x)).tendsto
    rw [hx] at t
    have tg := hf.continuousAt.tendsto.eventually (g.open_source.eventually_mem hy)
    filter_upwards [e.open_target.mem_nhds (mem_chart_target E x), t.eventually r,
      t.eventually ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hf), t.eventually tg] with z hz hr hdf hgz
    rw [deriv c z hz (hdf.mdifferentiableAt (by simp)) hgz, hr]
    exact (coords_at hg w hgz).symm
  have h := project_bracket_in_coordinates smooth (coords_diff ha) (coords_diff hb)
    (u := coords g u) (v := coords g v)
    (by rw [hq]; exact coords_diff hu) (by rw [hq]; exact coords_diff hv) (related ra) (related rb)
  rw [hq, coords_bracket ha hb, coords_bracket hu hv, coords_at hg _ hy,
    deriv _ _ (mem_chart_target E x) (by rw [hx]; exact hf.mdifferentiableAt (by simp))
      (by rw [hx]; exact hy), hx] at h
  exact hg.mfderiv_injective hy h

end NonlinearHodge.PaperGeometry.SemisimpleEnergy
