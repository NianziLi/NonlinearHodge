import ComplexFiberBundle.Geometry.GaugeTheory.HitchinStabilizerIdentityChart
import ComplexFiberBundle.Geometry.Hitchin.Moduli.HitchinOrbitSlice

/-! # The solution product for the surface representation equations -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NonlinearHodge.PaperGeometry.RelativeHolonomy

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A]
  {g : ℕ} {H : Subgroup Aˣ} {L : Submodule ℝ A}

private abbrev GeneratorModel (g : ℕ) (L : Submodule ℝ A) := Fin g × Bool → L

/-- One generator after exponential perturbation and simultaneous conjugation. -/
def conjugatedGenerator (u : Aˣ) (q v : L) : Aˣ :=
  exponentialUnit q.val * exponentialUnit v.val * u * (exponentialUnit q.val)⁻¹

/-- Simultaneous conjugation in the generator coordinates centered at
the given representation. The expression is defined on the ambient
vector space and agrees with group conjugation near the origin. -/
def conjugationInGeneratorChart (chart : MatrixGroupExponentialChart H L)
    (ρ : Weil.SurfaceGroup g →* H) (p : L × GeneratorModel g L) : GeneratorModel g L :=
  fun j =>
    let u := (ρ (PresentedGroup.of j)).val
    chart.coordinate (↑(conjugatedGenerator u p.1 (p.2 j) * u⁻¹ : Aˣ) : A)

omit [FiniteDimensional ℝ A] in
private theorem conjugatedGenerator_zero (u : Aˣ) :
    conjugatedGenerator u (0 : L) (0 : L) * u⁻¹ = 1 := by
  simp [conjugatedGenerator]

omit [FiniteDimensional ℝ A] in
private theorem contDiffAt_conjugatedGenerator (u : Aˣ) (j : Fin g × Bool) :
    ContDiffAt ℝ ∞
      (fun p : L × GeneratorModel g L =>
        (↑(conjugatedGenerator u p.1 (p.2 j) * u⁻¹ : Aˣ) : A)) 0 := by
  let fst := L.subtypeL.comp (ContinuousLinearMap.fst ℝ L (GeneratorModel g L))
  let atj := L.subtypeL.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Bool => L) j).comp
      (ContinuousLinearMap.snd ℝ L (GeneratorModel g L)))
  have expSmooth (D : L × GeneratorModel g L →L[ℝ] A) :
      ContDiffAt ℝ ∞ (fun x => NormedSpace.exp (D x)) 0 := by
    have hD := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := L × GeneratorModel g L) (F := A) D
    exact ((NormedSpace.exp_analytic (𝕂 := ℝ) (D 0)).contDiffAt).comp 0 hD.contDiffAt
  have hinv (z : L) : (↑(exponentialUnit z.val)⁻¹ : A) = NormedSpace.exp (-z.val) := by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℝ A
    rw [← Ring.inverse_unit, exponentialUnit_val, Ring.inverse_exp]
  simpa only [conjugatedGenerator, Units.val_mul, exponentialUnit_val, hinv] using!
    (((expSmooth fst).mul (expSmooth atj)).mul (contDiffAt_const (c := (u : A)))).mul
      (expSmooth (-fst)) |>.mul (contDiffAt_const (c := (↑u⁻¹ : A)))

omit [FiniteDimensional ℝ A] in
theorem contDiffAt_conjugationInGeneratorChart
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H) :
    ContDiffAt ℝ ∞ (conjugationInGeneratorChart chart ρ) 0 := by
  rw [contDiffAt_pi]
  intro j
  let u := (ρ (PresentedGroup.of j)).val
  have base : (↑(conjugatedGenerator u (0 : L) (0 : L) * u⁻¹ : Aˣ) : A) = 1 := by
    rw [conjugatedGenerator_zero,Units.val_one]
  have smooth := chart.smooth
  rw [← base] at smooth
  exact smooth.comp 0 (contDiffAt_conjugatedGenerator u j)

omit [FiniteDimensional ℝ A] in
private theorem hasRightDerivative_exponentialUnit (v : A) :
    HasRightDerivative (fun t : ℝ => exponentialUnit (t • v)) v := by
  simpa [HasRightDerivative, NormedSpace.exp_zero] using hasDerivAt_exp_smul_const' v (0 : ℝ)

omit [FiniteDimensional ℝ A] in
private theorem normalizedConjugation_hasDerivAt (u : Aˣ) (q v : L) :
    HasDerivAt (fun t : ℝ =>
      (↑(conjugatedGenerator u (t • q) (t • v) * u⁻¹ : Aˣ) : A))
      (q.val + v.val - matrixAdjoint u q.val) 0 := by
  have dq := hasRightDerivative_exponentialUnit q.val
  have dv := hasRightDerivative_exponentialUnit v.val
  have dconst (a : Aˣ) : HasRightDerivative (fun _ : ℝ => a) 0 := by
    simpa only [HasRightDerivative,zero_mul] using hasDerivAt_const (0 : ℝ) (a : A)
  have dd := ((((dq.mul dv).mul (dconst u)).mul dq.inv).mul (dconst u⁻¹))
  simpa [HasRightDerivative, conjugatedGenerator, sub_eq_add_neg] using dd

/-- In generator coordinates the differential consists of the
conjugation direction plus the perturbation of the generator. -/
theorem hasFDerivAt_conjugationInGeneratorChart
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L) :
    HasFDerivAt (conjugationInGeneratorChart chart ρ)
      ((((surfaceRelationCLM H L inv ρ).ker).subtypeL.comp
        (surfaceOrbitCLM H L inv ρ)).coprod (ContinuousLinearMap.id ℝ (GeneratorModel g L))) 0 := by
  let F := conjugationInGeneratorChart chart ρ
  have dF := ((contDiffAt_conjugationInGeneratorChart chart ρ).differentiableAt (by simp)).hasFDerivAt
  refine dF.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  funext j
  let u := (ρ (PresentedGroup.of j)).val
  let eval := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g × Bool => L) j
  have line : HasDerivAt (fun t : ℝ => t • p) p 0 := by
    simpa only [one_smul,id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const p
  have dLine := dF.comp_hasDerivAt_of_eq 0 line (zero_smul _ _).symm
  have dEval := eval.hasFDerivAt.comp_hasDerivAt 0 dLine
  have base : (↑(conjugatedGenerator u (0 : L) (0 : L) * u⁻¹ : Aˣ) : A) = 1 := by
    rw [conjugatedGenerator_zero,Units.val_one]
  have dc : HasFDerivAt chart.coordinate (fderiv ℝ chart.coordinate 1)
      (↑(conjugatedGenerator u (0 : L) (0 : L) * u⁻¹ : Aˣ) : A) := by
    rw [base]
    exact (chart.smooth.differentiableAt (by simp)).hasFDerivAt
  have d := dc.comp_hasDerivAt_of_eq (0 : ℝ)
    (normalizedConjugation_hasDerivAt u p.1 (p.2 j)) (by rw [zero_smul,zero_smul])
  have same : (fderiv ℝ F 0 p) j =
      fderiv ℝ chart.coordinate 1
        (p.1.val + (p.2 j).val - matrixAdjoint u p.1.val) := dEval.unique d
  change (fderiv ℝ F 0 p) j =
    (surfaceOrbitCLM H L inv ρ p.1).val j + p.2 j
  rw [same,surfaceOrbitCLM_apply]
  have e : ((p.1 - matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) p.1 + p.2 j : L) : A) =
      p.1.val + (p.2 j).val - matrixAdjoint u p.1.val := by
    rw [Submodule.coe_add, Submodule.coe_sub, matrixAdjointOn_val]
    change p.1.val - matrixAdjoint u p.1.val + (p.2 j).val = _
    abel
  rw [← e, chart.tangent]

omit [FiniteDimensional ℝ A] in
/-- The actual surface relation in exponential generator coordinates. -/
def surfaceSolution (ρ : Weil.SurfaceGroup g →* H) (v : GeneratorModel g L) : Prop :=
  Weil.handleWord (exponentialGenerators L (fun j => (ρ (PresentedGroup.of j)).val) v)
    (List.finRange g) = 1

omit [FiniteDimensional ℝ A] in
theorem surfaceSolution_zero (ρ : Weil.SurfaceGroup g →* H) :
    surfaceSolution (L := L) ρ 0 := by
  unfold surfaceSolution
  rw [exponentialGenerators_zero]
  exact Weil.representation_relation (H.subtype.comp ρ)

omit [FiniteDimensional ℝ A] in
/-- Exponentiating the output coordinates recovers the genuinely
conjugated group generators. -/
theorem eventually_exponentialGenerators_conjugationInGeneratorChart
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (expMem : ∀ q : L, exponentialUnit q.val ∈ H) :
    ∀ᶠ p : L × GeneratorModel g L in 𝓝 0, ∀ j,
      exponentialGenerators L (fun j => (ρ (PresentedGroup.of j)).val)
        (conjugationInGeneratorChart chart ρ p) j =
      conjugatedGenerator (ρ (PresentedGroup.of j)).val p.1 (p.2 j) := by
  apply Filter.eventually_all.mpr
  intro j
  let u := (ρ (PresentedGroup.of j)).val
  let a (p : L × GeneratorModel g L) := conjugatedGenerator u p.1 (p.2 j) * u⁻¹
  have aMem (p : L × GeneratorModel g L) : a p ∈ H := by
    exact H.mul_mem
      (H.mul_mem (H.mul_mem (H.mul_mem (expMem p.1) (expMem (p.2 j)))
        (ρ (PresentedGroup.of j)).property) (H.inv_mem (expMem p.1)))
      (H.inv_mem (ρ (PresentedGroup.of j)).property)
  have atOne : (a 0 : A) = 1 := by
    change (↑(conjugatedGenerator u 0 0 * u⁻¹ : Aˣ) : A) = 1
    rw [conjugatedGenerator_zero,Units.val_one]
  have near : Tendsto (fun p => (a p : A)) (𝓝 0) (𝓝 1) :=
    atOne ▸ (contDiffAt_conjugatedGenerator u j).continuousAt
  filter_upwards [near.eventually chart.rightInverse] with p hp
  have eq : exponentialUnit (chart.coordinate (a p : A)).val = a p :=
    Units.ext ((exponentialUnit_val _).trans (hp ⟨a p,aMem p⟩ rfl))
  change exponentialUnit (chart.coordinate (a p : A)).val * u = conjugatedGenerator u p.1 (p.2 j)
  rw [eq]
  exact inv_mul_cancel_right _ _

omit [FiniteDimensional ℝ A] in
/-- In a neighborhood of the base representation, conjugation
preserves the surface relation in both directions. -/
theorem eventually_surfaceSolution_conjugationInGeneratorChart
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (expMem : ∀ q : L, exponentialUnit q.val ∈ H) :
    ∀ᶠ p : L × GeneratorModel g L in 𝓝 0,
      surfaceSolution ρ (conjugationInGeneratorChart chart ρ p) ↔ surfaceSolution ρ p.2 := by
  filter_upwards [eventually_exponentialGenerators_conjugationInGeneratorChart chart ρ expMem]
    with p hp
  let u := fun j => (ρ (PresentedGroup.of j)).val
  let c := MulAut.conj (exponentialUnit p.1.val)
  have eq : exponentialGenerators L u (conjugationInGeneratorChart chart ρ p) =
      c.toMonoidHom ∘ exponentialGenerators L u p.2 := by
    funext j
    rw [hp j]
    simp only [conjugatedGenerator, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      c, u, MulAut.conj_apply, exponentialGenerators, mul_assoc]
  unfold surfaceSolution
  rw [eq, ← Weil.map_handleWord]
  change c (Weil.handleWord (exponentialGenerators L u p.2) (List.finRange g)) = 1 ↔
    Weil.handleWord (exponentialGenerators L u p.2) (List.finRange g) = 1
  exact ⟨fun h => c.injective (h.trans c.map_one.symm),fun h => h ▸ c.map_one⟩

omit [FiniteDimensional ℝ A] in
theorem eventually_conjugationInGeneratorChart_zero
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H) :
    ∀ᶠ v : GeneratorModel g L in 𝓝 0, conjugationInGeneratorChart chart ρ (0,v) = v := by
  have near : ∀ᶠ v : GeneratorModel g L in 𝓝 0, ∀ j,
      chart.coordinate (NormedSpace.exp (v j).val) = v j := by
    apply Filter.eventually_all.mpr
    intro j
    exact ((continuous_apply j).tendsto (0 : GeneratorModel g L)).eventually chart.leftInverse
  filter_upwards [near] with v h
  funext j
  let u := (ρ (PresentedGroup.of j)).val
  change chart.coordinate (↑(conjugatedGenerator u 0 (v j) * u⁻¹ : Aˣ) : A) = v j
  simpa [conjugatedGenerator, mul_assoc] using h j

private def rotateProduct (X Y Z : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] :
    (X × (Y × Z)) ≃L[ℝ] (Z × (X × Y)) where
  toFun p := (p.2.2,(p.1,p.2.1))
  invFun p := (p.2.1,(p.2.2,p.1))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_snd.snd.prodMk (continuous_fst.prodMk continuous_snd.fst)
  continuous_invFun := continuous_snd.fst.prodMk (continuous_snd.snd.prodMk continuous_fst)

set_option maxHeartbeats 800000 in
/-- In a split regular level, use the conjugation directions and
their complement to construct the local solution product. -/
private theorem solutionProduct_of_transversal {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    (D : E →L[ℝ] F) (onto : D.range = ⊤)
    (O : G →L[ℝ] D.ker) (S : Submodule ℝ (D.ker))
    (T : (G × S) ≃L[ℝ] D.ker) (applyT : ∀ z s, T (z,s) = O z + s.val)
    (f : E → F) (f0 : f 0 = 0) (fs : ContDiffAt ℝ ∞ f 0) (fd : HasFDerivAt f D 0)
    (act : G × E → E) (solution : E → Prop)
    (actSmooth : ContDiffAt ℝ ∞ act 0)
    (actDerivative : HasFDerivAt act
      (((D.ker).subtypeL.comp O).coprod (ContinuousLinearMap.id ℝ E)) 0)
    (invariant : ∀ᶠ p : G × E in 𝓝 0, solution (act p) ↔ f p.2 = 0)
    (identity : ∀ᶠ v : E in 𝓝 0, act (0,v) = v) :
    Nonempty (HitchinSlice.SolutionProduct ∞ act solution 0 ((D.ker).subtypeL.comp S.subtypeL)) := by
  let K := D.ker
  obtain ⟨right,hr⟩ := D.exists_rightInverse_of_surjective onto
  have rightInverse : Function.RightInverse right D := fun z => DFunLike.congr_fun hr z
  let inclusion : S →L[ℝ] E := K.subtypeL.comp S.subtypeL
  let pre := inclusion.coprod right
  let residual := f ∘ pre
  let ambient := ContinuousLinearEquiv.equivOfRightInverse D right rightInverse
  let productDeriv : (G × (S × F)) ≃L[ℝ] E :=
    ((rotateProduct G S F).trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr T)).trans ambient.symm
  have applyProduct (p : G × (S × F)) :
      productDeriv p = right p.2.2 + (O p.1).val + inclusion p.2.1 := by
    change ambient.symm (p.2.2,T (p.1,p.2.1)) = _
    rw [ContinuousLinearEquiv.equivOfRightInverse_symm_apply, applyT]
    change right p.2.2 + ((O p.1).val + inclusion p.2.1) = _
    rw [add_assoc]
  have preZero : pre ((0,0) : S × F) = 0 := pre.map_zero
  have residualAt : residual (0,0) = 0 := by
    change f (pre (0,0)) = 0
    rw [preZero,f0]
  have residualSmooth : ContDiffAt ℝ ∞ residual (0,0) :=
    (preZero.symm ▸ fs : ContDiffAt ℝ ∞ f (pre (0,0))).comp (0,0) pre.contDiff.contDiffAt
  let normal := ContinuousLinearEquiv.refl ℝ F
  have residualD : HasFDerivAt residual
      (normal.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ S F)) (0,0) := by
    refine ((preZero.symm ▸ fd : HasFDerivAt f D (pre (0,0))).comp (0,0) pre.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨s,n⟩
    change D (inclusion s + right n) = n
    rw [map_add, rightInverse n, show D (inclusion s) = 0 from s.val.property, zero_add]
  let insert : G × (S × F) →L[ℝ] G × E :=
    (ContinuousLinearMap.fst ℝ G (S × F)).prod (pre.comp (ContinuousLinearMap.snd ℝ G (S × F)))
  have productSmooth : ContDiffAt ℝ ∞ (fun p : G × (S × F) => act (p.1,pre p.2)) 0 :=
    (insert.map_zero.symm ▸ actSmooth : ContDiffAt ℝ ∞ act (insert 0)).comp 0 insert.contDiff.contDiffAt
  have productD : HasFDerivAt (fun p : G × (S × F) => act (p.1,pre p.2))
      productDeriv.toContinuousLinearMap 0 := by
    have h := actDerivative
    rw [← insert.map_zero] at h
    refine (h.comp 0 insert.hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change (O p.1).val + (inclusion p.2.1 + right p.2.2) = productDeriv p
    rw [applyProduct]
    abel
  have insertNear : Tendsto insert (𝓝 0) (𝓝 0) := insert.map_zero ▸ insert.continuous.tendsto 0
  have equationNear : ∀ᶠ p : G × (S × F) in 𝓝 0,
      solution (act (p.1,pre p.2)) ↔ residual p.2 = 0 :=
    insertNear.eventually invariant
  have identityNear : ∀ᶠ p : S × F in 𝓝 0, act (0,pre p) = pre p :=
    (show Tendsto pre (𝓝 0) (𝓝 0) from pre.map_zero ▸ pre.continuous.tendsto 0).eventually identity
  have P := HitchinSlice.exists_solution_product (n := ∞) (by simp)
    act pre solution residual normal residualAt residualSmooth residualD
    productDeriv productSmooth productD equationNear identityNear
  have sliceDerivative :
      productDeriv.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ G (S × F)).comp
        (ContinuousLinearMap.inl ℝ S F)) = inclusion := by
    apply ContinuousLinearMap.ext
    intro s
    change productDeriv (0,(s,0)) = inclusion s
    rw [applyProduct, map_zero, map_zero, Submodule.coe_zero, zero_add,zero_add]
  rw [sliceDerivative] at P
  change Nonempty (HitchinSlice.SolutionProduct ∞ act solution (pre 0) inclusion) at P
  rwa [pre.map_zero] at P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Near a regular surface representation, actual simultaneous
conjugation by small group elements and a transverse section give a
smooth product of the relation locus, in exponential generator
coordinates. The derivative of the section is the inclusion of the
complement of the infinitesimal orbit. -/
theorem surfaceRepresentation_solutionProduct
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    (expMem : ∀ v : L, exponentialUnit v.val ∈ H)
    (pairing : L ≃ₗ[ℝ] Module.Dual ℝ L)
    (preserves : ∀ a x y, pairing (matrixAdjointOn H L inv a x) (matrixAdjointOn H L inv a y) =
      pairing x y)
    (centralizer : ∀ q : L, (∀ j, matrixAdjointOn H L inv (ρ (PresentedGroup.of j)) q = q) → q = 0) :
    let K := (surfaceRelationCLM H L inv ρ).ker
    ∃ S : Submodule ℝ K, Nonempty (HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0 (K.subtypeL.comp S.subtypeL)) := by
  let D := surfaceRelationCLM H L inv ρ
  let equation := surfaceRelationInChart chart.toMatrixGroupIdentityChart ρ
  obtain ⟨S,T,applyT⟩ := surfaceOrbitCLM_exists_splitting inv ρ centralizer
  have onto : D.range = ⊤ := LinearMap.range_eq_top.mpr
    (surfaceRepresentation_relator_regular ρ (matrixAdjointOn H L inv) pairing
      preserves centralizer).2
  let u := fun j => (ρ (PresentedGroup.of j)).val
  let word := exponentialRelator L u (List.finRange g)
  have atOne : word 0 = 1 := by
    change (↑(Weil.handleWord (exponentialGenerators L u 0) (List.finRange g) : Aˣ) : A) = 1
    rw [exponentialGenerators_zero]
    have rel : Weil.handleWord u (List.finRange g) = 1 :=
      Weil.representation_relation (H.subtype.comp ρ)
    rw [rel, Units.val_one]
  have equation_at : equation 0 = 0 := by
    change chart.coordinate (word 0) = 0
    rw [atOne,chart.atOne]
  have equation_smooth : ContDiffAt ℝ ∞ equation 0 :=
    (show ContDiffAt ℝ ∞ chart.coordinate (word 0) from atOne.symm ▸ chart.smooth).comp _
      (contDiffAt_exponentialRelator L u (List.finRange g) 0)
  have solutionNear : ∀ᶠ v : GeneratorModel g L in 𝓝 0, equation v = 0 ↔ surfaceSolution ρ v :=
    surfaceRelationInChart_zero_iff chart.toMatrixGroupIdentityChart ρ expMem
  have equationNear : ∀ᶠ p : L × GeneratorModel g L in 𝓝 0,
      surfaceSolution ρ (conjugationInGeneratorChart chart ρ p) ↔ equation p.2 = 0 := by
    have near : Tendsto (Prod.snd : L × GeneratorModel g L → GeneratorModel g L) (𝓝 0) (𝓝 0) :=
      continuous_snd.tendsto 0
    filter_upwards [eventually_surfaceSolution_conjugationInGeneratorChart chart ρ expMem,
      near.eventually solutionNear] with p h₁ h₂
    exact h₁.trans h₂.symm
  refine ⟨S,solutionProduct_of_transversal D onto (surfaceOrbitCLM H L inv ρ) S T applyT
    equation equation_at equation_smooth
    (hasStrictFDerivAt_surfaceRelationInChart chart.toMatrixGroupIdentityChart inv ρ).hasFDerivAt
    (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ)
    (contDiffAt_conjugationInGeneratorChart chart ρ) (hasFDerivAt_conjugationInGeneratorChart chart ρ inv)
    equationNear (eventually_conjugationInGeneratorChart_zero chart ρ)⟩

section SolutionPath

variable {G U E : Type*}
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The local product identifies the kernel of the slice derivative
on curves of solutions with the infinitesimal orbit. -/
theorem stationary_slice_iff
    {act : G × E → E} {solution : E → Prop} {orbit : G →L[ℝ] E} {tangent : U →L[ℝ] E}
    (P : HitchinSlice.SolutionProduct ∞ act solution 0 tangent)
    (actAt : act 0 = 0)
    (dAct : HasFDerivAt act (orbit.coprod (ContinuousLinearMap.id ℝ E)) 0)
    {path : ℝ → E} {v : E}
    (atZero : path 0 = 0) (dpath : HasDerivAt path v 0)
    (solved : ∀ᶠ t in 𝓝 (0 : ℝ), solution (path t)) :
    HasDerivAt (fun t => (P.coordinates (path t)).2) 0 0 ↔
      ∃ z : G, v = orbit z := by
  let product : G × U → E :=
    fun p => act (p.1,P.sectionMap p.2)
  have productAt : product 0 = 0 := by
    change act (0,P.sectionMap 0) = 0
    rw [P.section_at]
    exact actAt
  have dProduct : HasFDerivAt product (orbit.coprod tangent) 0 := by
    have dsnd : HasFDerivAt (Prod.snd : G × U → U) (ContinuousLinearMap.snd ℝ G U) 0 :=
      hasFDerivAt_snd
    have dfst : HasFDerivAt (Prod.fst : G × U → G) (ContinuousLinearMap.fst ℝ G U) 0 :=
      hasFDerivAt_fst
    have ds := P.section_derivative.comp (0 : G × U) dsnd
    have dpi := dfst.prodMk ds
    have base : ((0 : G × U).1,(P.sectionMap ∘ Prod.snd) (0 : G × U)) = 0 := by
      simp [P.section_at]
    have dAt := dAct
    rw [← base] at dAt
    refine (dAt.comp 0 dpi).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    rfl
  let D := fderiv ℝ P.coordinates 0
  have dCoords : HasFDerivAt P.coordinates D 0 :=
    (P.coordinates_smooth.differentiableAt (by simp)).hasFDerivAt
  have dp : HasDerivAt (P.coordinates ∘ path) (D v) 0 :=
    dCoords.comp_hasDerivAt_of_eq 0 dpath atZero.symm
  have dLabel : HasDerivAt (fun t => (P.coordinates (path t)).2) (D v).2 0 :=
    (ContinuousLinearMap.snd ℝ G U).hasFDerivAt.comp_hasDerivAt 0 dp
  have coordAt : (P.coordinates ∘ path) 0 = 0 := by simp [atZero,P.coordinates_at]
  have near : Tendsto path (𝓝 0) (𝓝 0) := atZero ▸ dpath.continuousAt
  have cover : product ∘ P.coordinates ∘ path =ᶠ[𝓝 0] path := by
    filter_upwards [near.eventually P.covers,solved] with t ht hs
    exact ht hs
  have split : (orbit.coprod tangent) (D v) = v :=
    ((dProduct.comp_hasDerivAt_of_eq 0 dp coordAt.symm).congr_of_eventuallyEq cover.symm).unique dpath
  have inverse : D.comp (orbit.coprod tangent) = ContinuousLinearMap.id ℝ (G × U) := by
    have label : P.coordinates ∘ product =ᶠ[𝓝 (0 : G × U)] id :=
      P.parametrizes.mono fun _ h => h.2
    have dAt : HasFDerivAt P.coordinates D (product 0) := by
      simpa only [productAt] using dCoords
    exact (dAt.comp 0 dProduct).unique ((hasFDerivAt_id (0 : G × U)).congr_of_eventuallyEq label)
  constructor
  · intro zero
    have hs := dLabel.unique zero
    refine ⟨(D v).1,?_⟩
    simpa only [ContinuousLinearMap.coprod_apply, hs, map_zero, add_zero] using split.symm
  · rintro ⟨z,rfl⟩
    have h := DFunLike.congr_fun inverse (z,0)
    have hz : D (orbit z) = (z,0) := by
      simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.coprod_apply,
        map_zero,add_zero,ContinuousLinearMap.id_apply] using h
    change HasDerivAt _ 0 0
    simpa only [hz] using dLabel

end SolutionPath

set_option backward.isDefEq.respectTransparency false in
/-- A differentiable curve of solutions has stationary slice coordinates
exactly when its tangent is infinitesimal simultaneous conjugation. -/
theorem surfaceSolution_stationary_slice_iff
    (chart : MatrixGroupExponentialChart H L) (ρ : Weil.SurfaceGroup g →* H)
    (inv : ∀ (a : H) (v : L), matrixAdjoint a.val v.val ∈ L)
    {S : Submodule ℝ ((surfaceRelationCLM H L inv ρ).ker)}
    (P : HitchinSlice.SolutionProduct (𝕜 := ℝ) (U := ↥S) ∞
      (conjugationInGeneratorChart chart ρ) (surfaceSolution ρ) 0
      (((surfaceRelationCLM H L inv ρ).ker).subtypeL.comp S.subtypeL))
    {path : ℝ → GeneratorModel g L} {v : GeneratorModel g L}
    (atZero : path 0 = 0) (dpath : HasDerivAt path v 0)
    (solved : ∀ᶠ t in 𝓝 (0 : ℝ), surfaceSolution ρ (path t)) :
    HasDerivAt (fun t => (P.coordinates (path t)).2) 0 0 ↔
      ∃ z : L, v = (surfaceOrbitCLM H L inv ρ z).val := by
  exact stationary_slice_iff P
    (eventually_conjugationInGeneratorChart_zero chart ρ).self_of_nhds
    (hasFDerivAt_conjugationInGeneratorChart chart ρ inv) atZero dpath solved

end NonlinearHodge.PaperGeometry.RelativeHolonomy
