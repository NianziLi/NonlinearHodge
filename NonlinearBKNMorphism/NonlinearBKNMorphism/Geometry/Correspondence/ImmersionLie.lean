import NonlinearBKNMorphism.Geometry.Correspondence.FundamentalLie

/-!
# Naturality of Lie brackets along smooth maps

An immersion is the case needed for an orbit. Only the local relation
between the fields is necessary. In particular one may work with
positive codimension and without any inverse to the differential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling.Associated

open Bundle Filter Set VectorField
open scoped Manifold Topology ContDiff

variable {Y X E F : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E Y] [IsManifold 𝓘(ℝ,E) ∞ Y]
    [TopologicalSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]

local notation "JY" => 𝓘(ℝ,E)
local notation "JX" => 𝓘(ℝ,F)


private theorem bracket_model {u : E → F} {p : E}
    {a b : E → E} {A B : F → F} (hu : ContDiffAt ℝ ∞ u p)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hA : DifferentiableAt ℝ A (u p)) (hB : DifferentiableAt ℝ B (u p))
    (h : ∀ᶠ z in 𝓝 p, fderiv ℝ u z (a z) = A (u z))
    (k : ∀ᶠ z in 𝓝 p, fderiv ℝ u z (b z) = B (u z)) :
    fderiv ℝ u p (lieBracket ℝ a b p) = lieBracket ℝ A B (u p) := by
  have chain {v : E → E} {V : F → F} (hv : DifferentiableAt ℝ v p)
      (hV : DifferentiableAt ℝ V (u p))
      (e : ∀ᶠ z in 𝓝 p, fderiv ℝ u z (v z) = V (u z)) (w : E) :
      fderiv ℝ u p (fderiv ℝ v p w) + fderiv ℝ (fderiv ℝ u) p w (v p) =
        fderiv ℝ V (u p) (fderiv ℝ u p w) := by
    have ex : (fun z => fderiv ℝ u z (v z)) =ᶠ[𝓝 p] V ∘ u := e
    have d := ex.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_clm_apply ((hu.fderiv_right (m := 1) (by simp)).differentiableAt
      (by simp)) hv, fderiv_comp p hV (hu.differentiableAt (by simp))] at d
    exact DFunLike.congr_fun d w
  have hs := hu.isSymmSndFDerivAt (by simp)
  rw [lieBracket, map_sub, lieBracket, ← h.self_of_nhds, ← k.self_of_nhds,
    ← chain hb hB k, ← chain ha hA h, hs.eq (a p) (b p), add_sub_add_right_eq_sub]


private def coords (x : Y) (V : (y : Y) → TangentSpace JY y) (z : E) : E :=
  let c := chartAt E x
  mfderiv JY JY c (c.symm z) (V (c.symm z))

omit [IsManifold JY ∞ Y] in
private theorem coords_apply (x : Y) (V : (y : Y) → TangentSpace JY y)
    {y : Y} (hy : y ∈ (chartAt E x).source) :
    coords x V (chartAt E x y) = mfderiv JY JY (chartAt E x) y (V y) := by
  exact congrArg (fun z => (show E from mfderiv JY JY (chartAt E x) z (V z)))
    ((chartAt E x).left_inv hy)

private theorem coords_center (x : Y) (V : (y : Y) → TangentSpace JY y) :
    coords x V (chartAt E x x) = V x :=
  (coords_apply x V (mem_chart_source E x)).trans (chart_self x _)

private theorem coords_diff {x : Y} {V : (y : Y) → TangentSpace JY y}
    (hV : MDifferentiableAt JY (JY).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle JY Y)) x) :
    DifferentiableAt ℝ (coords x V) (chartAt E x x) := by
  let c := chartAt E x
  have hc := (mdifferentiable_chart (I := JY) x).symm.mdifferentiableAt
    (c.map_source (mem_chart_source _ _))
  have hv := mdifferentiableAt_components x V hV
  apply MDifferentiableAt.differentiableAt
  exact MDifferentiableAt.comp (g := fun y =>
    (show E from mfderiv JY JY c y (V y))) (c x)
    (by rw [c.left_inv (mem_chart_source _ _)]; exact hv) hc

private theorem coords_bracket {x : Y} {V W : (y : Y) → TangentSpace JY y}
    (hV : MDifferentiableAt JY (JY).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle JY Y)) x)
    (hW : MDifferentiableAt JY (JY).tangent
      (fun y => (⟨y, W y⟩ : TangentBundle JY Y)) x) :
    lieBracket ℝ (coords x V) (coords x W) (chartAt E x x) = mlieBracket JY V W x := by
  have hv := mdifferentiableAt_components x V hV
  have hw := mdifferentiableAt_components x W hW
  refine Eq.trans ?_ (bracket_in_chart x V W _ _ hv hw (fun _ => rfl) (fun _ => rfl)).symm
  rw [lieBracket, coords_center, coords_center]
  exact congrArg₂ (fun v w : E => v - w) (coord_deriv hw _) (coord_deriv hv _)


variable {f : Y → X} {x : Y}

private def localMap (E F : Type*) [TopologicalSpace E] [TopologicalSpace F]
    [ChartedSpace E Y] [ChartedSpace F X]
    (f : Y → X) (x : Y) : E → F :=
  (chartAt F (f x) ∘ f) ∘ (chartAt E x).symm

omit [NormedSpace ℝ E] [IsManifold JY ∞ Y] [NormedSpace ℝ F] [IsManifold JX ∞ X] in
private theorem localMap_center (f : Y → X) (x : Y) :
    localMap E F f x (chartAt E x x) = chartAt F (f x) (f x) := by
  simp only [localMap, Function.comp_apply, (chartAt E x).left_inv (mem_chart_source _ _)]

private theorem localMap_smooth (hf : ContMDiffAt JY JX ∞ f x) :
    ContDiffAt ℝ ∞ (localMap E F f x) (chartAt E x x) := by
  let c := chartAt E x
  let e := chartAt F (f x)
  have hc := (contMDiffOn_chart_symm (I := JY) (x := x) (n := ∞)).contMDiffAt
    (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))
  have he := (contMDiffOn_chart (I := JX) (x := f x) (n := ∞)).contMDiffAt
    (e.open_source.mem_nhds (mem_chart_source _ _))
  apply ContMDiffAt.contDiffAt
  exact ContMDiffAt.comp (g := ⇑e ∘ f) (c x)
    (by rw [c.left_inv (mem_chart_source _ _)]; exact he.comp x hf) hc

private theorem localMap_deriv {y : Y}
    (hc : y ∈ (chartAt E x).source)
    (he : f y ∈ (chartAt F (f x)).source)
    (hf : MDifferentiableAt JY JX f y) (v : E) :
    fderiv ℝ (localMap E F f x) (chartAt E x y)
        (mfderiv JY JY (chartAt E x) y v) =
      mfderiv JX JX (chartAt F (f x)) (f y) (mfderiv JY JX f y v) := by
  have hd := (mdifferentiable_chart (I := JX) (f x)).mdifferentiableAt he
  exact (pull_deriv hc (hd.comp y hf) v).trans (DFunLike.congr_fun (mfderiv_comp y hd hf) v)


private theorem localMap_related {V : (y : Y) → TangentSpace JY y}
    {V' : (z : X) → TangentSpace JX z}
    (hf : ContMDiffAt JY JX ∞ f x)
    (hv : ∀ᶠ y in 𝓝 x, mfderiv JY JX f y (V y) = V' (f y)) :
    ∀ᶠ z in 𝓝 (chartAt E x x),
      fderiv ℝ (localMap E F f x) z (coords x V z) = coords (f x) V' (localMap E F f x z) := by
  let c := chartAt E x
  let e := chartAt F (f x)
  have hc : c.symm (c x) = x := c.left_inv (mem_chart_source _ _)
  have ht : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    simpa only [hc] using
      (c.continuousAt_symm (c.map_source (mem_chart_source _ _))).tendsto
  have hd := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp (hf.of_le (by simp))
  have he : ∀ᶠ y in 𝓝 x, f y ∈ e.source :=
    hf.continuousAt.eventually (e.open_source.eventually_mem (mem_chart_source _ _))
  filter_upwards [c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)),
    ht.eventually he, ht.eventually hd, ht.eventually hv] with z hz he' hd' hv'
  have h := localMap_deriv (x := x) (c.map_target hz) he'
    (hd'.mdifferentiableAt (by simp)) (V (c.symm z))
  rw [c.right_inv hz, hv'] at h
  exact h.trans (coords_apply (f x) V' he').symm


/-- Brackets of related fields remain related. Fields need only be
differentiable as sections at the two specified points. -/
theorem mlieBracket_related {V W : (y : Y) → TangentSpace JY y}
    {V' W' : (z : X) → TangentSpace JX z}
    (hf : ContMDiffAt JY JX ∞ f x)
    (hV : MDifferentiableAt JY (JY).tangent
      (fun y => (⟨y, V y⟩ : TangentBundle JY Y)) x)
    (hW : MDifferentiableAt JY (JY).tangent
      (fun y => (⟨y, W y⟩ : TangentBundle JY Y)) x)
    (hV' : MDifferentiableAt JX (JX).tangent
      (fun z => (⟨z, V' z⟩ : TangentBundle JX X)) (f x))
    (hW' : MDifferentiableAt JX (JX).tangent
      (fun z => (⟨z, W' z⟩ : TangentBundle JX X)) (f x))
    (hv : ∀ᶠ y in 𝓝 x, mfderiv JY JX f y (V y) = V' (f y))
    (hw : ∀ᶠ y in 𝓝 x, mfderiv JY JX f y (W y) = W' (f y)) :
    mfderiv JY JX f x (mlieBracket JY V W x) = mlieBracket JX V' W' (f x) := by
  have h := bracket_model (localMap_smooth hf)
    (coords_diff hV) (coords_diff hW)
    (by rw [localMap_center]; exact coords_diff hV')
    (by rw [localMap_center]; exact coords_diff hW')
    (localMap_related (V := V) (V' := V') hf hv)
    (localMap_related (V := W) (V' := W') hf hw)
  rw [localMap_center, coords_bracket hV hW, coords_bracket hV' hW'] at h
  have hd := localMap_deriv (x := x) (mem_chart_source E x) (mem_chart_source F (f x))
    (hf.mdifferentiableAt (by simp)) (mlieBracket JY V W x)
  erw [chart_self, chart_self] at hd
  exact hd.symm.trans h

end NonlinearBKNMorphism.Coupling.Associated
