import NonlinearBKNMorphism.Examples.Morphisms.NoncompactAtlas

/-!
# A common parameter domain on the square torus

Translate the sheet over zero to each base point. The coordinate
vector fields of the preferred charts agree everywhere since every
inverse chart has the same underlying map, the quotient projection.
-/

noncomputable section
namespace NonlinearBKNMorphism.GraphDegree.Noncompact

open Complex Filter Elliptic Translation Coupling TopologicalSpace
open scoped Topology Manifold ContDiff NonlinearBKNMorphism.Subexamples.Conic.Elliptic

local notation "R₁" => 𝓘(ℝ,ℂ)

theorem torusProjection_smooth : ContMDiff R₁ R₁ ∞ πT := by
  intro z
  obtain ⟨m,n,h⟩ := sheet_change _ _ (center_mem (πT z))
  have hd : ContDiffAt ℝ ∞ (fun w => sheet (center (πT z)) (πT w)) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h
  exact contMDiffAt_iff.mpr ⟨cover.continuous.continuousAt,hd.contDiffWithinAt⟩

theorem torusProjection_derivative (z b : ℂ) : Global.D ℂ ℂ πT z b = b := by
  obtain ⟨m,n,h⟩ := sheet_change _ _ (center_mem (πT z))
  have hd : HasMFDerivAt R₁ R₁ πT z (ContinuousLinearMap.id ℝ ℂ) :=
    ⟨cover.continuous.continuousAt,
      (((hasFDerivAt_id (𝕜 := ℝ) z).add_const _).congr_of_eventuallyEq h).hasFDerivWithinAt⟩
  exact DFunLike.congr_fun hd.mfderiv b

theorem torus_baseAxis (s : Torus) (b : ℂ) (y : Torus) : Global.baseAxis s b y = b := by
  unfold Global.baseAxis
  rw [show ⇑(chartAt ℂ s).symm = πT from sheet_symm (center s)]
  exact torusProjection_derivative _ _

def torusDisk : Opens ℂ := ⟨(sheet 0).target,(sheet 0).open_target⟩

theorem torusDisk_zero : 0 ∈ torusDisk :=
  (cover.isLocalHomeomorph πT square.lattice.toAddSubgroup).self_mem_localInverseAt_target

theorem torusDisk_inj : Set.InjOn πT (torusDisk : Set ℂ) :=
  fun _ hu _ hv eq => (sheet_left 0 hu).symm.trans ((congrArg (sheet 0) eq).trans (sheet_left 0 hv))

def torusParam (s : Torus) : OpenPartialHomeomorph ℂ Torus :=
  (sheet 0).symm.trans (Homeomorph.addRight s).toOpenPartialHomeomorph

theorem torusParam_apply (s : Torus) (z : ℂ) : torusParam s z = πT z + s := by
  change (sheet 0).symm z + s = _
  rw [sheet_symm]

theorem torusParam_zero (s : Torus) : torusParam s 0 = s := by
  rw [torusParam_apply,map_zero,zero_add]

theorem torusParam_mem (s : Torus) : (torusDisk : Set ℂ) ⊆ (torusParam s).source :=
  fun _ h => ⟨h,Set.mem_univ _⟩

theorem torusParam_eq (s : Torus) : ⇑(torusParam s) = πT ∘ (fun z => z + center s) := by
  funext z
  rw [torusParam_apply,Function.comp_apply,map_add,show πT (center s) = s from
    (cover.surjective s).choose_spec]

theorem torusParam_smooth (s : Torus) : ContMDiff R₁ R₁ ∞ (torusParam s) := by
  rw [torusParam_eq]
  exact torusProjection_smooth.comp (contDiff_id.add contDiff_const).contMDiff

theorem torusParam_derivative (s : Torus) (z b : ℂ) :
    Global.D ℂ ℂ (torusParam s) z b = b := by
  rw [torusParam_eq]
  have ha := (hasFDerivAt_id (𝕜 := ℝ) z).add_const (center s)
  have h := mfderiv_comp z ((torusProjection_smooth _).mdifferentiableAt (by simp))
    ha.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,ha.fderiv] at h
  exact (DFunLike.congr_fun h b).trans (torusProjection_derivative _ _)

theorem torusParam_smooth_inv (s : Torus) :
    ContMDiffOn R₁ R₁ ∞ (torusParam s).symm (torusParam s).target := by
  intro y hy
  apply ContMDiffAt.contMDiffWithinAt
  apply contMDiffAt_iff.mpr
  refine ⟨(torusParam s).continuousAt_symm hy,?_⟩
  let a := chartAt ℂ y y
  have ha : πT a = y := sheet_right _ (center_mem _)
  have hs : πT (center s) = s := (cover.surjective s).choose_spec
  have hm : πT (a - center s) ∈ (sheet 0).source := by
    rw [map_sub,ha,hs,sub_eq_add_neg]
    exact hy.2
  obtain ⟨m,n,h⟩ := sheet_change _ _ hm
  have ht : ContDiffAt ℝ ∞ (fun w => sheet 0 (πT w)) (a - center s) :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h
  have hd : ContDiffAt ℝ ∞ (fun z => z - center s) a := contDiffAt_id.sub contDiffAt_const
  have he : (fun w => sheet 0 (πT w)) ∘ (fun z => z - center s) =
      ⇑(torusParam s).symm ∘ ⇑(chartAt ℂ y).symm := by
    funext z
    rw [Function.comp_apply,map_sub,hs,Function.comp_apply,
      show ⇑(chartAt ℂ y).symm = πT from sheet_symm (center y)]
    rw [sub_eq_add_neg]
    rfl
  have hr := ht.comp a hd
  rw [he] at hr
  exact hr.contDiffWithinAt

end NonlinearBKNMorphism.GraphDegree.Noncompact

