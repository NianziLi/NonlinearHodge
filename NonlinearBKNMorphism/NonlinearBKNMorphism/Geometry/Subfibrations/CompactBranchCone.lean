import NonlinearBKNMorphism.Geometry.Subfibrations.CompactBranchCoordinates

/-!
# Real cones on images of hypersurfaces

A regular complex hypersurface has two fewer real parameters than the
ambient space. Adding the radial parameter leaves one unused coordinate.
The equal-dimensional Jacobian theorem thus gives zero measure for the
resulting cone, with no measurability hypothesis on the parameter set.
-/

noncomputable section
namespace NonlinearBKNMorphism.Subfibrations.CompactBranch

open Set Filter Topology NonlinearHodge.PaperGeometry
open scoped Manifold ContDiff

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

set_option maxHeartbeats 1200000

open MeasureTheory

def cone (b : D) (A : Set D) : Set D :=
  {z | ∃ x ∈ A, ∃ t : ℝ, z = b + t • (x - b)}

variable [MeasurableSpace D] [BorelSpace D] (μ : Measure D) [μ.IsAddHaarMeasure]
  (b : D)

omit [FiniteDimensional ℂ D] [BorelSpace D] [μ.IsAddHaarMeasure] in
theorem cone_null_of_cover {T ι : Type*} {C : Set ι} (hc : C.Countable)
    {f : T → D} {A : Set T} {U : ι → Set T} (h : A ⊆ ⋃ i ∈ C, U i)
    (hz : ∀ i ∈ C, μ (cone b (f '' U i)) = 0) :
    μ (cone b (f '' A)) = 0 := by
  refine measure_mono_null (t := ⋃ i ∈ C, cone b (f '' U i)) ?_ ((measure_biUnion_null_iff hc).mpr hz)
  rintro z ⟨_,⟨x,hx,rfl⟩,t,rfl⟩
  obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (h hx)
  exact mem_iUnion₂.mpr ⟨i,hi,_,⟨x,hx',rfl⟩,t,rfl⟩

private theorem image_null {g : D → D} {V : Set D}
    (h : ∀ x ∈ V, DifferentiableAt ℝ g x ∧ ∃ v : D, v ≠ 0 ∧
      ∀ t : ℝ, g (x + t • v) = g x) : μ (g '' V) = 0 := by
  let _ : FiniteDimensional ℝ D := Module.Finite.trans (R := ℝ) ℂ D
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := μ) (f := g) (s := V) (f' := fderiv ℝ g)
    (fun x hx => (h x hx).1.hasFDerivAt.hasFDerivWithinAt) ?_
  intro x hx
  obtain ⟨hd,v,hv,he⟩ := h x hx
  have hb : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have ha := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hb (by simp)
  have hn : fderiv ℝ g x v = 0 :=
    ha.unique ((hasDerivAt_const (0:ℝ) (g x)).congr_of_eventuallyEq (Eventually.of_forall he))
  change LinearMap.det (fderiv ℝ g x).toLinearMap = 0
  rw [LinearMap.det_eq_zero_iff_ker_ne_bot]
  exact fun h₀ => hv (show v ∈ (⊥ : Submodule ℝ D) from
    h₀ ▸ (show v ∈ LinearMap.ker (fderiv ℝ g x).toLinearMap from hn))

private theorem radial_projection {L : D →L[ℂ] ℂ} {u : D} (hu : L u = 1)
    {V : Set D} {f : D → D} (hf : ∀ x ∈ V, DifferentiableAt ℂ f x) :
    μ (cone b (f '' (V ∩ L ⁻¹' {0}))) = 0 := by
  let P := ContinuousLinearMap.id ℂ D - L.smulRight u
  have hP (x : D) : P x = x - L x • u := rfl
  let g := fun x => b + (L x).re • (f (P x) - b)
  have h : cone b (f '' (V ∩ L ⁻¹' {0})) ⊆ g '' (P ⁻¹' V) := by
    rintro z ⟨_,⟨y,⟨hy,h₀⟩,rfl⟩,t,rfl⟩
    change L y = 0 at h₀
    have h₁ : L (y + (t:ℂ) • u) = t := by rw [map_add,h₀,map_smul,hu,zero_add,smul_eq_mul,mul_one]
    have h₂ : P (y + (t:ℂ) • u) = y := by rw [hP,h₁,add_sub_cancel_right]
    refine ⟨y + (t:ℂ) • u,show P _ ∈ V from h₂.symm ▸ hy,?_⟩
    simp only [g,h₁,h₂,Complex.ofReal_re]
  refine measure_mono_null h (image_null μ ?_)
  intro x hx
  have hd := (hf (P x) hx).comp x P.differentiableAt
  have hL : DifferentiableAt ℝ (fun w => (L w).re) x :=
    Complex.reCLM.differentiableAt.comp x (L.differentiableAt.restrictScalars ℝ)
  refine ⟨(hL.smul ((hd.restrictScalars ℝ).sub_const b)).const_add b,Complex.I • u,
    smul_ne_zero Complex.I_ne_zero (fun h₀ => by simp [h₀] at hu),?_⟩
  intro t
  have h₁ : (L (x + t • Complex.I • u)).re = (L x).re := by
    rw [map_add,← Complex.coe_smul,map_smul,map_smul,hu]
    simp
  have h₂ : P (x + t • Complex.I • u) = P x := by
    rw [map_add,← Complex.coe_smul,map_smul,map_smul,show P u = 0 by rw [hP,hu,one_smul,sub_self],
      smul_zero,smul_zero,add_zero]
  simp only [g,h₁,h₂]

theorem regular_cone {f : D → D} {g : D → ℂ} {x : D} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (hn : fderiv ℂ g x ≠ 0) :
    ∃ V ∈ 𝓝 x, μ (cone b (f '' (V ∩ g ⁻¹' {0}))) = 0 := by
  let _ := FiniteDimensional.completeSpace ℂ D
  let L := fderiv ℂ g x
  have hl : Function.Surjective L.toLinearMap :=
    LinearMap.surjective_iff_ne_zero.mpr (fun h => hn (by ext v; exact DFunLike.congr_fun h v))
  obtain ⟨u,hu⟩ := hl 1
  change L u = 1 at hu
  let F := fun z => z - x + (g z - L (z - x)) • u
  have hF : ContDiffAt ℂ 1 F x :=
    (contDiffAt_id.sub (contDiffAt_const (c := x))).add
      ((hg.contDiffAt.sub (L.contDiff.contDiffAt.comp x (contDiffAt_id.sub (contDiffAt_const (c := x))))).smul
        contDiffAt_const)
  have dt := (hasFDerivAt_id (𝕜 := ℂ) x).sub_const x
  have dF : HasFDerivAt F (ContinuousLinearEquiv.refl ℂ D).toContinuousLinearMap x := by
    have h := dt.fun_add ((hg.differentiableAt.hasFDerivAt.fun_sub (L.hasFDerivAt.comp x dt)).smul_const u)
    simp only [ContinuousLinearMap.comp_id,show fderiv ℂ g x = L from rfl,sub_self,
      ContinuousLinearMap.zero_smulRight,add_zero] at h
    exact h
  let k := hF.toOpenPartialHomeomorph F dF one_ne_zero
  have hk : x ∈ k.source := hF.mem_toOpenPartialHomeomorph_source dF one_ne_zero
  have hi : ContDiffAt ℂ 1 k.symm (k x) := hF.to_localInverse dF one_ne_zero
  let V := {y | DifferentiableAt ℂ (f ∘ k.symm) y}
  have hv : V ∈ 𝓝 (k x) := by
    have he : AnalyticAt ℂ f (k.symm (k x)) := by rwa [k.left_inv hk]
    filter_upwards [hi.eventually (by simp),hi.continuousAt.eventually he.eventually_analyticAt]
      with y hy hy' using hy'.differentiableAt.comp y hy.differentiableAt_one
  refine ⟨k.source ∩ k ⁻¹' V,inter_mem (k.open_source.mem_nhds hk) (k.continuousAt hk hv),
    measure_mono_null ?_ (radial_projection μ b hu (V := V) (f := f ∘ k.symm) (fun _ h => h))⟩
  rintro z ⟨_,⟨y,⟨⟨hy,hy'⟩,he⟩,rfl⟩,t,rfl⟩
  change g y = 0 at he
  refine ⟨f y,⟨k y,⟨hy',?_⟩,by rw [Function.comp_apply,k.left_inv hy]⟩,t,rfl⟩
  change L (F y) = 0
  simp [F,he,hu]

end NonlinearBKNMorphism.Subfibrations.CompactBranch
