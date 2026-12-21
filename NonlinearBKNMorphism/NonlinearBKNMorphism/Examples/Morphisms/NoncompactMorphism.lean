import NonlinearBKNMorphism.Examples.Morphisms.NoncompactMetric
import NonlinearBKNMorphism.Examples.Morphisms.NoncompactAtlas
import NonlinearBKNMorphism.Examples.Morphisms.WeierstrassSphere

/-!
# Example 6.13 on the quotient and the projective line

Both components use their actual manifold charts. In a preferred source
chart the second component is the elliptic function of the fiber coordinate
alone. Its manifold derivative intertwines horizontal lifts but is nonzero
on the induced Higgs vector at a regular point.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation DegreeChange Sections Coupling.Global
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

local notation "R₁" => 𝓘(ℝ,ℂ)
local notation "R₂" => 𝓘(ℝ,ℂ × ℂ)
local notation "C₁" => 𝓘(ℂ,ℂ)
local notation "C₂" => 𝓘(ℂ,ℂ × ℂ)
abbrev Target := Torus × Sphere

scoped instance targetCharts : ChartedSpace (ℂ × ℂ) Target :=
  prodChartedSpace ℂ Torus ℂ Sphere

scoped instance targetReal : IsManifold R₂ ∞ Target := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := R₁) (I' := R₁) (n := ∞) Torus Sphere

scoped instance targetComplex : IsManifold C₂ ∞ Target := by
  rw [modelWithCornersSelf_prod]
  exact IsManifold.prod (I := C₁) (I' := C₁) (n := ∞) Torus Sphere

private theorem target_chart (x y : Target) (hy : y ∈ (chartAt (ℂ × ℂ) x).source)
    (v : ℂ × ℂ) :
    mfderiv R₂ R₂ (chartAt (ℂ × ℂ) x) y v =
      (v.1,mfderiv R₁ R₁ (chartAt ℂ x.2) y.2 v.2) := by
  have h₁ : MDifferentiableAt R₁ R₁ (chartAt ℂ x.1) y.1 :=
    ((contMDiffOn_chart (I := R₁) (x := x.1) (n := ∞)).contMDiffAt
      ((chartAt ℂ x.1).open_source.mem_nhds hy.1)).mdifferentiableAt (by simp)
  have h₂ : MDifferentiableAt R₁ R₁ (chartAt ℂ x.2) y.2 :=
    ((contMDiffOn_chart (I := R₁) (x := x.2) (n := ∞)).contMDiffAt
      ((chartAt ℂ x.2).open_source.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have he : mfderiv R₁ R₁ (chartAt ℂ x.1) y.1 v.1 = v.1 := by
    have hc := center_mem y.1
    have h : πT (chartAt ℂ y.1 y.1) ∈ (sheet (center x.1)).source := by
      rw [show πT (chartAt ℂ y.1 y.1) = y.1 from sheet_right _ hc]
      exact hy.1
    obtain ⟨m,n,e⟩ := sheet_change _ _ h
    unfold mfderiv
    rw [ite_eq_left h₁]
    change fderivWithin ℝ (sheet (center x.1) ∘ (sheet (center y.1)).symm)
      (Set.range (id : ℂ → ℂ)) (chartAt ℂ y.1 y.1) v.1 = _
    rw [Set.range_id,fderivWithin_univ,sheet_symm]
    exact DFunLike.congr_fun
      (e.fderiv_eq.trans (((hasFDerivAt_id (𝕜 := ℝ) _).add_const
        ((m : ℂ) + n * I)).fderiv)) v.1
  have hh : (mfderiv R₂ R₂ (chartAt (ℂ × ℂ) x) y : ℂ × ℂ →L[ℝ] ℂ × ℂ) =
      (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ (chartAt ℂ x.1) y.1).prodMap
        (show ℂ →L[ℝ] ℂ from mfderiv R₁ R₁ (chartAt ℂ x.2) y.2) := by
    rw [modelWithCornersSelf_prod]
    have he' := mfderiv_prodMap (p := y) h₁ h₂
    rw [chartedSpaceSelf_prod] at he'
    exact he'
  exact (DFunLike.congr_fun hh v).trans (Prod.ext he rfl)

private theorem target_projector :
    ContMDiff ((R₂).prod R₂) ((R₂).prod R₂) ∞ (fun p : TangentBundle R₂ Target =>
      (⟨p.1,(0,(show ℂ × ℂ from p.2).2)⟩ : TangentBundle R₂ Target)) := by
  intro p
  let e := trivializationAt (ℂ × ℂ) (TangentSpace R₂) p.1
  have hid : ContMDiffAt ((R₂).prod R₂) ((R₂).prod R₂) ∞ (id : TangentBundle R₂ Target → _) p :=
    contMDiffAt_id
  obtain ⟨hπ,hv⟩ := Bundle.contMDiffAt_totalSpace_iff.mp hid
  refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨hπ,?_⟩
  let A := (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  have hA : ContMDiffAt ((R₂).prod R₂) R₂ ∞ (fun t : TangentBundle R₂ Target => A (e t).2) p :=
    (contMDiffAt_iff_contDiffAt.mpr A.contDiff.contDiffAt).comp p hv
  apply hA.congr_of_eventuallyEq
  let c := chartAt (ℂ × ℂ) p.1
  filter_upwards [hπ.continuousAt.eventually (c.open_source.eventually_mem
    (mem_chart_source _ _))] with t ht
  have eq (u : TangentBundle R₂ Target) (hu : u.1 = t.1) :
      (e u).2 = mfderiv R₂ R₂ c u.1 u.2 := by
    have hh : MDifferentiableAt R₂ R₂ c u.1 :=
      ((contMDiffOn_chart (I := R₂) (x := p.1) (n := ∞)).contMDiffAt
        (c.open_source.mem_nhds (hu.symm ▸ ht))).mdifferentiableAt (by simp)
    unfold e
    rw [TangentBundle.trivializationAt_apply, mfderiv, ite_eq_left hh]
    rfl
  let v : ℂ × ℂ := t.2
  exact (eq ⟨t.1,(0,v.2)⟩ rfl).trans ((target_chart p.1 t.1 ht (0,v.2)).trans
    (congrArg A ((eq t rfl).trans (target_chart p.1 t.1 ht v)).symm))

/-- The product connection of the projective-line bundle. -/
def productConnection : RealConnection ℂ ℂ (@Prod.fst Torus Sphere) where
  smoothProjection := by rw [modelWithCornersSelf_prod]; exact contMDiff_fst
  lift _ := LinearMap.inl ℝ ℂ ℂ
  right x b := by
    have he : (mfderiv R₂ R₁ Prod.fst x : ℂ × ℂ →L[ℝ] ℂ) = ContinuousLinearMap.fst ℝ ℂ ℂ := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_fst
    exact DFunLike.congr_fun he (b,0)
  smooth := by
    convert target_projector using 1
    funext p
    have he : (mfderiv R₂ R₁ Prod.fst p.1 : ℂ × ℂ →L[ℝ] ℂ) =
        ContinuousLinearMap.fst ℝ ℂ ℂ := by
      rw [modelWithCornersSelf_prod]
      exact mfderiv_fst
    let v : ℂ × ℂ := p.2
    apply congrArg (fun w : ℂ × ℂ => (⟨p.1,w⟩ : TangentBundle R₂ Target))
    change v - ((show ℂ × ℂ →L[ℝ] ℂ from mfderiv R₂ R₁ Prod.fst p.1) v,0) = (0,v.2)
    rw [he]
    exact Prod.ext (sub_self v.1) (sub_zero v.2)

open VectorField

private def axis (a : ℂ) (p : ℂ × ℂ) : TangentSpace R₂ p := (a,0)

private theorem pull_product (r : Torus) (a : ℂ) (x : Target)
    (hx : x.1 ∈ (chartAt ℂ r).source) :
    mpullback R₂ R₂ (extChartAt R₂ x) (axis a) =ᶠ[𝓝 x]
      horizontalAxis productConnection r a := by
  filter_upwards [(chartAt (ℂ × ℂ) x).open_source.eventually_mem (mem_chart_source _ x),
    continuousAt_fst.eventually ((chartAt ℂ r).open_source.eventually_mem hx)] with y hy hπ
  have he := isInvertible_mfderiv_extChartAt (I := R₂) (x := x) (y := y)
    (by rwa [extChartAt_source])
  apply he.inverse_apply_eq.mpr
  unfold horizontalAxis
  rw [base_axis r a hπ]
  exact ((target_chart x y hy (a,0)).trans
    (congrArg (fun v : TangentSpace R₁ (chartAt ℂ x.2 y.2) => (a,(show ℂ from v)))
      (map_zero (mfderiv R₁ R₁ (chartAt ℂ x.2) y.2)))).symm

theorem product_flat (r : Torus) (x : Target) (hx : x.1 ∈ (chartAt ℂ r).source) (a b : ℂ) :
    curvatureAxis productConnection r a b x = 0 := by
  have hmin : minSmoothness ℝ 2 = 2 := by
    unfold minSmoothness
    simp [show IsRCLikeNormedField ℝ from inferInstance]
  let _ : IsManifold R₂ (minSmoothness ℝ 2) Target := by rw [hmin]; infer_instance
  have hd (v : ℂ) : MDifferentiableAt R₂ ((R₂).prod R₂)
      (fun z => (⟨z,axis v z⟩ : TangentBundle R₂ (ℂ × ℂ))) (extChartAt R₂ x x) := by
    apply ContMDiffAt.mdifferentiableAt (n := ∞) _ (by simp)
    refine Bundle.contMDiffAt_totalSpace_iff.mpr ⟨contMDiffAt_id,?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have h := mpullback_mlieBracket (I := R₂) (I' := R₂) (f := ⇑(extChartAt R₂ x))
    (x₀ := x) (V := axis a) (W := axis b) (hd a) (hd b)
    (contMDiffAt_extChartAt (n := ∞)) (by rw [hmin]; simp)
  have he := h.trans ((pull_product r a x hx).mlieBracket_vectorField_eq (pull_product r b x hx))
  have hb : mlieBracket R₂ (axis a) (axis b) = 0 := by
    change mlieBracketWithin R₂ (axis a) (axis b) Set.univ = _
    rw [mlieBracketWithin_eq_lieBracketWithin]
    change lieBracketWithin ℝ (fun _ : ℂ × ℂ => (a,(0 : ℂ))) (fun _ => (b,0)) Set.univ =
      (0 : ℂ × ℂ → ℂ × ℂ)
    rw [lieBracketWithin_univ]
    funext p
    simp [lieBracket]
  rw [hb] at he
  exact he.symm.trans (map_zero _)

variable (q : ℝ) (h₀ : 0 < q) (h₁ : q < 1)

def value (x : Source q h₀ h₁) : Sphere := sphereValue (morphism q h₀ h₁ x).2

def mapToProduct (x : Source q h₀ h₁) : Target := (projection q h₀ h₁ x,value q h₀ h₁ x)

theorem map_agrees (x : Source q h₀ h₁) :
    mapToProduct q h₀ h₁ x =
      ((morphism q h₀ h₁ x).1,sphereValue (morphism q h₀ h₁ x).2) :=
  Prod.ext (over_base q h₀ h₁ x).symm rfl

/-- In every chart, the descended sphere coordinate agrees with the
punctured-plane map, even over an elliptic pole. -/
theorem value_chart (a : ℂ) (x : Source q h₀ h₁) (hx : x ∈ (chart q h₀ h₁ a).source) :
    value q h₀ h₁ x = spherePunctured q h₀ h₁ ((chart q h₀ h₁ a) x).2 := by
  let p := chart q h₀ h₁ a x
  have h : write q h₀ h₁ p = x := (chart q h₀ h₁ a).left_inv hx
  exact (congrArg (value q h₀ h₁) h.symm).trans rfl

def zAt (x : Source q h₀ h₁) : ℂ := (chartAt (ℂ × ℂ) x x).2

theorem zAt_ne (x : Source q h₀ h₁) : zAt q h₀ h₁ x ≠ 0 :=
  fiber_ne q h₀ h₁ _ _

theorem zAt_surjective (s : Torus) (z : ℂ) (hz : z ≠ 0) :
    ∃ x, projection q h₀ h₁ x = s ∧ zAt q h₀ h₁ x = z := by
  let a := center s
  let x := write q h₀ h₁ (sheet a s,z)
  have hx : projection q h₀ h₁ x = s := sheet_right a (center_mem _)
  refine ⟨x,hx,?_⟩
  change (read q h₀ h₁ (center (projection q h₀ h₁ x)) x).2 = _
  rw [hx]
  exact congrArg Prod.snd (read_write q h₀ h₁ a (p := (sheet a s,z))
    ((sheet a).map_source (center_mem _)) hz)

theorem value_local (x : Source q h₀ h₁) :
    value q h₀ h₁ =ᶠ[𝓝 x] spherePunctured q h₀ h₁ ∘ Prod.snd ∘ chartAt (ℂ × ℂ) x := by
  filter_upwards [(chartAt (ℂ × ℂ) x).open_source.eventually_mem (mem_chart_source _ _)] with y hy
  exact value_chart q h₀ h₁ (center (projection q h₀ h₁ x)) y hy

section Differential

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 ℂ]
  (hψ : ∀ z : ℂ, z ≠ 0 → ContMDiffAt 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) ∞ (spherePunctured q h₀ h₁) z)

include hψ

private theorem smooth_value :
    ContMDiff 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ) ∞ (value q h₀ h₁) := by
  intro x
  have hc : ContMDiffAt 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ × ℂ) ∞ (chartAt (ℂ × ℂ) x) x :=
    contMDiffAt_extChartAt (I := 𝓘(𝕜,ℂ × ℂ))
  have hs : ContMDiffAt 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ) ∞ (Prod.snd ∘ (chartAt (ℂ × ℂ) x)) x :=
    (contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd).comp x hc
  have hz : ContMDiffAt 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) ∞ (spherePunctured q h₀ h₁)
      ((Prod.snd ∘ (chartAt (ℂ × ℂ) x)) x) := hψ _ (zAt_ne q h₀ h₁ x)
  exact (hz.comp x hs).congr_of_eventuallyEq (value_local q h₀ h₁ x)

private theorem smooth_map :
    ContMDiff 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ × ℂ) ∞ (mapToProduct q h₀ h₁) := by
  have h := (projection_smooth q h₀ h₁ 𝕜).prodMk (smooth_value q h₀ h₁ hψ)
  rw [← modelWithCornersSelf_prod] at h
  exact h

private theorem diff_value [IsManifold 𝓘(𝕜,ℂ × ℂ) 1 (Source q h₀ h₁)]
    (x : Source q h₀ h₁) (v : ℂ × ℂ) :
    mfderiv 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ) (value q h₀ h₁) x v =
      mfderiv 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) (spherePunctured q h₀ h₁) (zAt q h₀ h₁ x) v.2 := by
  let c := chartAt (ℂ × ℂ) x
  have hc : MDifferentiableAt 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ × ℂ) c x :=
    (contMDiffAt_extChartAt (I := 𝓘(𝕜,ℂ × ℂ)) (n := 1)).mdifferentiableAt one_ne_zero
  have hs : MDifferentiableAt 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ) Prod.snd (c x) :=
    mdifferentiableAt_iff_differentiableAt.mpr differentiableAt_snd
  have hz : MDifferentiableAt 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) (spherePunctured q h₀ h₁)
      ((Prod.snd ∘ (chartAt (ℂ × ℂ) x)) x) := (hψ _ (zAt_ne q h₀ h₁ x)).mdifferentiableAt (by simp)
  have he := (value_local q h₀ h₁ x).mfderiv_eq (I := 𝓘(𝕜,ℂ × ℂ)) (I' := 𝓘(𝕜,ℂ))
  have hd : fderiv 𝕜 (@Prod.snd ℂ ℂ) (c x) = ContinuousLinearMap.snd 𝕜 ℂ ℂ :=
    (ContinuousLinearMap.snd 𝕜 ℂ ℂ).hasFDerivAt.fderiv
  rw [mfderiv_comp x hz (hs.comp x hc), mfderiv_comp x hs hc, mfderiv_eq_fderiv, hd] at he
  have hself : (mfderiv 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ × ℂ) c x : ℂ × ℂ →L[𝕜] ℂ × ℂ) =
      ContinuousLinearMap.id 𝕜 _ := mfderiv_extChartAt_self (I := 𝓘(𝕜,ℂ × ℂ)) (x := x)
  exact (DFunLike.congr_fun he v).trans (congrArg (fun w : ℂ × ℂ =>
    mfderiv 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) (spherePunctured q h₀ h₁) (zAt q h₀ h₁ x) w.2)
      (DFunLike.congr_fun hself v))

private theorem diff_map [IsManifold 𝓘(𝕜,ℂ × ℂ) 1 (Source q h₀ h₁)]
    (x : Source q h₀ h₁) (v : ℂ × ℂ) :
    mfderiv 𝓘(𝕜,ℂ × ℂ) 𝓘(𝕜,ℂ × ℂ) (mapToProduct q h₀ h₁) x v =
      (v.1,(show ℂ from
        mfderiv 𝓘(𝕜,ℂ) 𝓘(𝕜,ℂ) (spherePunctured q h₀ h₁) (zAt q h₀ h₁ x) v.2)) := by
  have h := mfderiv_prodMk ((projection_smooth q h₀ h₁ 𝕜).mdifferentiable (by simp) x)
    ((smooth_value q h₀ h₁ hψ).mdifferentiable (by simp) x)
  rw [← modelWithCornersSelf_prod] at h
  exact (DFunLike.congr_fun h v).trans
    (Prod.ext (projection_derivative q h₀ h₁ 𝕜 x v) (diff_value q h₀ h₁ hψ x v))

end Differential

theorem holomorphic_map : ContMDiff C₂ C₂ ∞ (mapToProduct q h₀ h₁) :=
  smooth_map q h₀ h₁ (spherePunctured_smooth q h₀ h₁)

theorem smooth_real_map : ContMDiff R₂ R₂ ∞ (mapToProduct q h₀ h₁) :=
  smooth_map q h₀ h₁ (spherePunctured_real_smooth q h₀ h₁)

/-- The real tangent equation defining a flat morphism. -/
theorem flat_morphism (x : Source q h₀ h₁) (v : ℂ) :
    mfderiv R₂ R₂ (mapToProduct q h₀ h₁) x ((connection q h₀ h₁).lift x v) =
      productConnection.lift (mapToProduct q h₀ h₁ x) v := by
  have hm := diff_map q h₀ h₁ (spherePunctured_real_smooth q h₀ h₁) x (v,0)
  exact hm.trans (Prod.ext rfl (map_zero _))

/-- The Higgs coefficient in the preferred real tangent identification. -/
def higgs (x : Source q h₀ h₁) (v : ℂ) : ℂ × ℂ :=
  (0,Metric.T q v (chartAt (ℂ × ℂ) x x))

theorem higgs_vertical (x : Source q h₀ h₁) (v : ℂ) :
    mfderiv R₂ R₁ (projection q h₀ h₁) x (higgs q h₀ h₁ x v) = 0 :=
  projection_derivative q h₀ h₁ ℝ x _

theorem horizontal_eq_flatLift (x : Source q h₀ h₁) (v : ℂ) :
    (connection q h₀ h₁).lift x v = Metric.flatLift q (chartAt (ℂ × ℂ) x x) v :=
  (Metric.flatLift_apply _ _ _).symm


/-- Simultaneous transformation of point and differential under a single
deck element, in the conventions of the harmonic-metric calculations. -/
theorem frame_shift (a : ℂ) (x : Source q h₀ h₁) (hx : x ∈ (chart q h₀ h₁ a).source) :
    ∃ m n : ℤ, chart q h₀ h₁ a x = Metric.shift q m n (chartAt (ℂ × ℂ) x x) ∧
      (mfderiv R₂ R₂ (chart q h₀ h₁ a) x : ℂ × ℂ →L[ℝ] ℂ × ℂ) =
        fderiv ℝ (Metric.shift q m n) (chartAt (ℂ × ℂ) x x) := by
  let c := chartAt (ℂ × ℂ) x
  have ht : c x ∈ c.target := c.map_source (mem_chart_source _ _)
  have hs : πT (c x).1 ∈ (sheet a).source := by
    change c.symm (c x) ∈ (chart q h₀ h₁ a).source
    rw [c.left_inv (mem_chart_source _ _)]
    exact hx
  obtain ⟨m,n,he⟩ := read_write_change q h₀ h₁ a hs ht.2
  have he' : chart q h₀ h₁ a x = change q m n (c x) := by
    have he' : chart q h₀ h₁ a (c.symm (c x)) = change q m n (c x) := he.eq_of_nhds
    rwa [c.left_inv (mem_chart_source _ _)] at he'
  have hd : ContMDiffAt R₂ R₂ ∞ (chart q h₀ h₁ a) x :=
    contMDiffAt_iff.mpr ⟨(chart q h₀ h₁ a).continuousAt hx,
      ((show ContDiffAt ℝ ∞ (change q m n) (c x) from
        (contDiffAt_fst.add contDiffAt_const).prodMk
          (contDiffAt_const.mul contDiffAt_snd)).congr_of_eventuallyEq he).contDiffWithinAt⟩
  have eq : change q m n = Metric.shift q m n := by
    funext z
    simp only [change,Metric.shift,real_smul,Complex.ofReal_zpow]
  refine ⟨m,n,he'.trans (congrFun eq _),?_⟩
  unfold mfderiv
  rw [ite_eq_left (hd.mdifferentiableAt (by simp))]
  change fderivWithin ℝ (read q h₀ h₁ a ∘ write q h₀ h₁)
    (Set.range (id : ℂ × ℂ → ℂ × ℂ)) (c x) = _
  rw [Set.range_id,fderivWithin_univ,he.fderiv_eq,eq]

/-- The source Higgs field has the claimed coefficient in every overlapping
flat frame. Its transformation is computed from the actual chart derivative. -/
theorem higgs_chart (a : ℂ) (x : Source q h₀ h₁)
    (hx : x ∈ (chart q h₀ h₁ a).source) (v : ℂ) :
    mfderiv R₂ R₂ (chart q h₀ h₁ a) x (higgs q h₀ h₁ x v) =
      (0, Metric.T q v (chart q h₀ h₁ a x)) := by
  obtain ⟨m,n,he,hd⟩ := frame_shift q h₀ h₁ a x hx
  rw [he]
  refine (DFunLike.congr_fun hd (higgs q h₀ h₁ x v)).trans ?_
  exact (Metric.shift_deriv q m n (chartAt (ℂ × ℂ) x x) (higgs q h₀ h₁ x v)).trans
    (Prod.ext rfl (Metric.shift_lifts q m n (chartAt (ℂ × ℂ) x x) v).2.1.symm)

/-- The full real two-form in the preferred tangent identifications. -/
def totalForm (x : Source q h₀ h₁) := Metric.omegaX q (chartAt (ℂ × ℂ) x x)

theorem totalForm_chart (a : ℂ) (x : Source q h₀ h₁)
    (hx : x ∈ (chart q h₀ h₁ a).source) :
    (Metric.omegaX q (chart q h₀ h₁ a x)).compContinuousLinearMap
      (show ℂ × ℂ →L[ℝ] ℂ × ℂ from mfderiv R₂ R₂ (chart q h₀ h₁ a) x) =
        totalForm q h₀ h₁ x := by
  obtain ⟨m,n,he,hd⟩ := frame_shift q h₀ h₁ a x hx
  rw [he,hd]
  exact Metric.omegaX_shift h₀ _ _ _

theorem comoment_chart (a : ℂ) (x : Source q h₀ h₁) (hx : x ∈ (chart q h₀ h₁ a).source)
    (t : ℝ) :
    Metric.globalMu q h₀ h₁ x t =
      Metric.mu q (chart q h₀ h₁ a x).1 (chart q h₀ h₁ a x).2 t := by
  let p := chart q h₀ h₁ a x
  have h : write q h₀ h₁ p = x := (chart q h₀ h₁ a).left_inv hx
  have hp : p.2 ≠ 0 := (chart q h₀ h₁ a).map_source hx |>.2
  have hm := Metric.globalMu_apply h₀ h₁ p.1 (Complex.log p.2) t
  rw [Complex.exp_log hp] at hm
  exact (congrArg (fun y => Metric.globalMu q h₀ h₁ y t) h.symm).trans hm

/-- Above every base point, the real and complex derivatives both violate
the Higgs equation with the zero target field, at a common source point. -/
theorem not_higgs_in_fiber (s : Torus) :
    ∃ x : Source q h₀ h₁, projection q h₀ h₁ x = s ∧
      mfderiv R₂ R₂ (mapToProduct q h₀ h₁) x (higgs q h₀ h₁ x 1) ≠ 0 ∧
      mfderiv C₂ C₂ (mapToProduct q h₀ h₁) x (higgs q h₀ h₁ x 1) ≠ 0 := by
  obtain ⟨z,hz,hc,hr⟩ := spherePunctured_defects q h₀ h₁
  obtain ⟨x,hx,h⟩ := zAt_surjective q h₀ h₁ s z hz
  subst z
  have he : higgs q h₀ h₁ x 1 = (0,-(Real.log q : ℂ) / 2 * zAt q h₀ h₁ x) := by
    change ((0 : ℂ),-(Real.log q : ℂ) / 2 * 1 * zAt q h₀ h₁ x) = _
    rw [mul_one]
  refine ⟨x,hx,?_,?_⟩
  · rw [he]
    intro hn
    exact hr (congrArg Prod.snd
      ((diff_map q h₀ h₁ (spherePunctured_real_smooth q h₀ h₁) x _).symm.trans hn))
  · rw [he]
    intro hn
    exact hc (congrArg Prod.snd
      ((diff_map q h₀ h₁ (spherePunctured_smooth q h₀ h₁) x _).symm.trans hn))

/-- Flatness and failure of the Higgs equation on the actual quotients. -/
theorem example_6_13_manifolds :
    ¬ CompactSpace (Source q h₀ h₁) ∧
    ContMDiff C₂ C₂ ∞ (mapToProduct q h₀ h₁) ∧
    ContMDiff R₂ R₂ ∞ (mapToProduct q h₀ h₁) ∧
    (∀ x, (mapToProduct q h₀ h₁ x).1 = projection q h₀ h₁ x) ∧
    (∀ x v, mfderiv R₂ R₂ (mapToProduct q h₀ h₁) x ((connection q h₀ h₁).lift x v) =
      productConnection.lift (mapToProduct q h₀ h₁ x) v) ∧
    ¬ (∀ x v, mfderiv R₂ R₂ (mapToProduct q h₀ h₁) x (higgs q h₀ h₁ x v) = 0) := by
  refine ⟨noncompact q h₀ h₁,holomorphic_map q h₀ h₁,smooth_real_map q h₀ h₁,
    fun _ => rfl,flat_morphism q h₀ h₁,?_⟩
  intro he
  obtain ⟨x,_,hr,_⟩ := not_higgs_in_fiber q h₀ h₁ 0
  exact hr (he x 1)

end NonlinearBKNMorphism.GraphDegree.Noncompact
