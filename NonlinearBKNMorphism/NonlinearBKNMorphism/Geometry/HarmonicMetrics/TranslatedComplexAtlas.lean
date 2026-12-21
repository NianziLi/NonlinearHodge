import NonlinearBKNMorphism.Geometry.FlatBundles.AdmissibleFlatMorphism
import NonlinearBKNMorphism.Analysis.ComplexAnalysis.MultiComplexAnalytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section
open MulOpposite
namespace NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup


variable (G : ReductiveGroup)

abbrev Endomorphism := (Fin G.n → ℂ) →L[ℂ] (Fin G.n → ℂ)
abbrev A := Endomorphism G × (Endomorphism G)ᵐᵒᵖ

private def pair (u : LinearUnits G.n) : A G :=
  (LinearMap.toContinuousLinearMap u.val, op (LinearMap.toContinuousLinearMap (u⁻¹).val))

/-- Include both the matrix and its inverse. The opposite multiplication
makes this a homomorphism also on the second coordinate. -/
def rep : G.Points →* A G where
  toFun g := pair G g.val
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rep_injective : Function.Injective (rep G) := by
  intro x y h
  apply Subtype.ext
  apply Units.ext
  exact congrArg (fun a : A G => a.1.toLinearMap) h

theorem rep_inversion :
    ∃ j : A G →L[ℂ] A G, ∀ g : G.Points, j (rep G g) = rep G g⁻¹ := by
  let j : A G →ₗ[ℂ] A G :=
    { toFun := fun a => (unop a.2, op a.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨j.toContinuousLinearMap, fun _ => rfl⟩

private def mat : Endomorphism G ≃ₗ[ℂ] Matrix (Fin G.n) (Fin G.n) ℂ :=
  LinearMap.toContinuousLinearMap.symm.trans LinearMap.toMatrix'

private def linearCoords : A G ≃ₗ[ℂ] (Slot G.n → ℂ) where
  toFun a i := mat G (if i.1 then a.1 else unop a.2) i.2.1 i.2.2
  invFun c := ((mat G).symm (fun i j => c (true,i,j)),
    op ((mat G).symm (fun i j => c (false,i,j))))
  left_inv a := by
    apply Prod.ext
    · exact (mat G).symm_apply_apply a.1
    · exact congrArg op ((mat G).symm_apply_apply (unop a.2))
  right_inv c := by
    funext i
    rcases i with ⟨b,i,j⟩
    cases b
    · exact congrArg (fun m : Matrix (Fin G.n) (Fin G.n) ℂ => m i j)
        ((mat G).apply_symm_apply (fun i j => c (false,i,j)))
    · exact congrArg (fun m : Matrix (Fin G.n) (Fin G.n) ℂ => m i j)
        ((mat G).apply_symm_apply (fun i j => c (true,i,j)))
  map_add' a b := by
    funext i
    rcases i with ⟨q,i,j⟩
    cases q <;> simp
  map_smul' c a := by
    funext i
    rcases i with ⟨q,i,j⟩
    cases q <;> simp

def coords : A G ≃L[ℂ] (Slot G.n → ℂ) :=
  (linearCoords G).toContinuousLinearEquiv

private theorem coords_pair (u : LinearUnits G.n) : coords G (pair G u) = entries u := by
  funext i
  change LinearMap.toMatrix' (if i.1 then (pair G u).1 else unop (pair G u).2).toLinearMap
    i.2.1 i.2.2 = entries u i
  rw [LinearMap.toMatrix'_apply]
  unfold entries
  rcases i with ⟨q,i,j⟩
  have h : (Pi.single j 1 : Fin G.n → ℂ) = fun l => if l = j then 1 else 0 := by
    funext l
    by_cases hl : l = j <;> simp [hl]
  rw [h]
  cases q <;> rfl

theorem coords_rep (g : G.Points) : coords G (rep G g) = G.coord g :=
  coords_pair G g.val

private theorem poly_diff (P : MvPolynomial (Slot G.n) ℂ) :
    Differentiable ℂ (fun b : A G => MvPolynomial.eval (coords G b) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    exact differentiable_const _
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((differentiable_pi.mp (coords G).differentiable) i)

private theorem product_test (a : A G)
    (h : ∀ f : A G → ℂ, Differentiable ℂ f → (∀ g, f (rep G g) = 0) → f a = 0)
    (X Y : A G →L[ℂ] Endomorphism G)
    (hxy : ∀ g, X (rep G g) * Y (rep G g) = 1) :
    X a * Y a = 1 := by
  ext v i
  have hd := X.differentiable.clm_apply (Y.differentiable.clm_apply (differentiable_const v))
  apply sub_eq_zero.mp
  apply h (fun b => X b (Y b v) i - v i)
  · exact (differentiable_pi.mp hd i).sub (differentiable_const _)
  · intro g
    exact sub_eq_zero.mpr (congrArg (fun F : Endomorphism G => F v i) (hxy g))

/-- The two inverse equations recover a unit, then algebraic closedness
of the original subgroup recovers the point itself. -/
theorem rep_closed (a : A G)
    (h : ∀ f : A G → ℂ, Differentiable ℂ f → (∀ g, f (rep G g) = 0) → f a = 0) :
    a ∈ Set.range (rep G) := by
  let X : A G →L[ℂ] Endomorphism G := ContinuousLinearMap.fst ℂ _ _
  let Y : A G →L[ℂ] Endomorphism G :=
    ((opLinearEquiv ℂ (M := Endomorphism G)).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (ContinuousLinearMap.snd ℂ _ _)
  have hxy : X a * Y a = 1 := by
    apply product_test G a h X Y
    intro g
    exact congrArg LinearMap.toContinuousLinearMap g.val.val_inv
  have hyx : Y a * X a = 1 := by
    apply product_test G a h Y X
    intro g
    exact congrArg LinearMap.toContinuousLinearMap g.val.inv_val
  let u : LinearUnits G.n :=
    ⟨(X a).toLinearMap, (Y a).toLinearMap,
      congrArg ContinuousLinearMap.toLinearMap hxy,
      congrArg ContinuousLinearMap.toLinearMap hyx⟩
  have hcoord : coords G a = entries u := coords_pair G u
  have hu : u ∈ (G.subgroup : Set (LinearUnits G.n)) := by
    rw [← G.closed]
    intro P hP
    rw [← hcoord]
    apply h _ (poly_diff G P)
    intro g
    rw [coords_rep]
    exact hP g.val g.property
  exact ⟨⟨u,hu⟩, rfl⟩

end NzLean.NonlinearHarmonicMetrics.Definition520.ReductiveGroup
end

noncomputable section
open Set Filter NormedSpace
open scoped ContDiff Topology
open NonlinearHodge.PaperGeometry.MultiComplexRegularity

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas


variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]
  {L : Type*} [Group L] (i : L →* A)


/-- The linear tangent equations obtained from the entire ideal of the
subgroup in its faithful representation. -/
def matrixTangent : Submodule ℂ A where
  carrier := {v | ∀ f : A → ℂ, ContDiff ℂ ∞ f → (∀ g, f (i g) = 0) →
    fderiv ℂ f 1 v = 0}
  zero_mem' := by intro f _ _; exact map_zero _
  add_mem' := by
    intro a b ha hb f hf he
    rw [map_add,ha f hf he,hb f hf he,add_zero]
  smul_mem' := by
    intro c v hv f hf he
    rw [map_smul,hv f hf he,smul_zero]

omit [FiniteDimensional ℂ A] in
private lemma tangent_field {v : A} (hv : v ∈ matrixTangent i)
    (f : A → ℂ) (hf : ContDiff ℂ ∞ f) (he : ∀ g, f (i g) = 0) (g : L) :
    fderiv ℂ f (i g) (i g * v) = 0 := by
  let μ := ContinuousLinearMap.mul ℂ A (i g)
  have e : μ 1 = i g := mul_one _
  have h := hv (f ∘ μ) (hf.comp μ.contDiff) (by
    intro y
    change f (i g * i y) = 0
    rw [← map_mul,he])
  rw [fderiv_comp 1 (hf.differentiable (by simp) _) μ.differentiableAt,
    μ.fderiv,ContinuousLinearMap.comp_apply,e] at h
  exact h

omit [FiniteDimensional ℂ A] in
private lemma iterated_zero {v : A} (hv : v ∈ matrixTangent i)
    [CompleteSpace A] (r : ℕ) (f : A → ℂ) (hf : ContDiff ℂ ∞ f)
    (he : ∀ g, f (i g) = 0) :
    iteratedDeriv r (fun z : ℂ => f (exp (z • v))) 0 = 0 := by
  induction r generalizing f with
  | zero =>
    simpa [iteratedDeriv_zero] using he 1
  | succ r ih =>
    let D := fun x => fderiv ℂ f x (x * v)
    have hD : ContDiff ℂ ∞ D :=
      (hf.fderiv_right (by simp)).clm_apply (contDiff_id.mul contDiff_const)
    have d : deriv (fun z : ℂ => f (exp (z • v))) = fun z : ℂ => D (exp (z • v)) := by
      funext z
      have h := ((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt z
        (hasDerivAt_exp_smul_const v z)
      exact h.deriv
    rw [iteratedDeriv_succ',d]
    exact ih D hD (tangent_field i hv f hf he)

def HolomorphicallyClosed : Prop :=
  ∀ a : A, (∀ f : A → ℂ, Differentiable ℂ f → (∀ g, f (i g) = 0) → f a = 0) →
    a ∈ Set.range i

/-- All complex exponentials of tangent vectors lie in the group. Along
the exponential curve each successive derivative of a defining function
is another function vanishing on the subgroup. -/
theorem exp_mem (h : HolomorphicallyClosed i) {v : A} (hv : v ∈ matrixTangent i) :
    exp v ∈ Set.range i := by
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  let _ : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  let _ : IsScalarTower ℝ ℂ A := IsScalarTower.restrictScalars ℝ ℂ A
  apply h
  intro f hf he
  have cf : ContDiff ℂ ∞ f :=
    contDiffOn_univ.mp ((differentiableOn_analyticOnNhd isOpen_univ hf.differentiableOn
      ).contDiffOn isOpen_univ.uniqueDiffOn)
  let F := fun z : ℂ => f (exp (z • v))
  have dF : Differentiable ℂ F := fun z =>
    (hf _).comp z (hasDerivAt_exp_smul_const v z).differentiableAt
  have eq : F =ᶠ[𝓝 (0 : ℂ)] (fun _ => (0 : ℂ)) := by
    apply analyticOrderAt_eq_top.mp
    rw [ENat.eq_top_iff_forall_ge]
    intro k
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (dF.analyticAt 0)).mpr
    intro r _
    exact iterated_zero i hv r f cf he
  have an : AnalyticOnNhd ℂ F univ := fun z _ => dF.analyticAt z
  have z := congrFun (an.eq_of_eventuallyEq analyticOnNhd_const eq) 1
  simpa [F] using z

/-- Finitely many equations already detect every direction transverse to
the tangent space. Minimize the nullity, adding one equation at a time. -/
private theorem finite_test :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (_ : FiniteDimensional ℂ Y) (F : A → Y),
      ContDiff ℂ ∞ F ∧ (∀ g, F (i g) = 0) ∧
      (∀ v, fderiv ℂ F 1 v = 0 → v ∈ matrixTangent i) := by
  classical
  let dim (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℂ Y] (F : A → Y) :=
    Module.finrank ℂ (LinearMap.ker (fderiv ℂ F 1).toLinearMap)
  let R (m : ℕ) : Prop :=
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y)
      (_ : FiniteDimensional ℂ Y) (F : A → Y),
      ContDiff ℂ ∞ F ∧ (∀ g, F (i g) = 0) ∧ dim Y F = m
  have h : ∃ m, R m := by
    refine ⟨_,ℂ,inferInstance,inferInstance,inferInstance,fun _ => 0,contDiff_const,fun _ => rfl,rfl⟩
  obtain ⟨Y,ny,sy,fy,F,hF,hg,hD⟩ := Nat.find_spec h
  refine ⟨Y,ny,sy,fy,F,hF,hg,?_⟩
  intro v hv f hf hz
  let G := fun a => (F a, f a)
  have hmin : dim Y F ≤ dim (Y × ℂ) G := by
    rw [hD]
    exact Nat.find_min' h ⟨Y × ℂ,inferInstance,inferInstance,inferInstance,G,hF.prodMk hf,
        fun a => Prod.ext (hg a) (hz a),rfl⟩
  have hd : fderiv ℂ G 1 = (fderiv ℂ F 1).prod (fderiv ℂ f 1) :=
    ((hF.differentiable (by simp) 1).hasFDerivAt.prodMk
      (hf.differentiable (by simp) 1).hasFDerivAt).fderiv
  have le : LinearMap.ker (fderiv ℂ G 1).toLinearMap ≤
      LinearMap.ker (fderiv ℂ F 1).toLinearMap := by
    intro x hx
    change fderiv ℂ G 1 x = 0 at hx
    rw [hd] at hx
    exact congrArg Prod.fst hx
  have eq := Submodule.eq_of_le_of_finrank_le le hmin
  have hGv : v ∈ LinearMap.ker (fderiv ℂ G 1).toLinearMap := eq.symm ▸
    (show v ∈ LinearMap.ker (fderiv ℂ F 1).toLinearMap from hv)
  change fderiv ℂ G 1 v = 0 at hGv
  rw [hd] at hGv
  exact congrArg Prod.snd hGv

private theorem split_injection {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (P : U →L[ℂ] V) (hp : Function.Injective P) :
    ∃ Q : V →L[ℂ] U, ∀ v, Q (P v) = v := by
  obtain ⟨q,hq⟩ := LinearMap.exists_leftInverse_of_injective P.toLinearMap
    (LinearMap.ker_eq_bot.mpr hp)
  exact ⟨q.toContinuousLinearMap,fun v => DFunLike.congr_fun hq v⟩

private theorem transverse_test (P : A →L[ℂ] matrixTangent i)
    (hp : ∀ v : matrixTangent i, P v.val = v) :
    ∃ U : Set A, IsOpen U ∧ (1 : A) ∈ U ∧
      ∀ (a b : L), i a ∈ U → i b ∈ U → P (i a - 1) = P (i b - 1) → i a = i b := by
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  obtain ⟨Y,ny,sy,fy,F,hF,hg,hker⟩ := finite_test i
  let D := P.prod (fderiv ℂ F 1)
  have hD : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro x hx
    have hx' : P x = 0 := congrArg Prod.fst hx
    have hfx : fderiv ℂ F 1 x = 0 := congrArg Prod.snd hx
    have hmem := hker x hfx
    have e : (⟨x,hmem⟩ : matrixTangent i) = 0 := (hp ⟨x,hmem⟩).symm.trans hx'
    exact congrArg Subtype.val e
  obtain ⟨Q,hQ⟩ := split_injection D hD
  let g (a : A) := Q (P a,F a)
  have dg : HasFDerivAt g ((ContinuousLinearEquiv.refl ℂ A) : A →L[ℂ] A) 1 := by
    have e : Q.comp D = ((ContinuousLinearEquiv.refl ℂ A) : A →L[ℂ] A) :=
      ContinuousLinearMap.ext hQ
    rw [← e]
    exact Q.hasFDerivAt.comp 1
      (P.hasFDerivAt.prodMk (hF.differentiable (by simp) 1).hasFDerivAt)
  have cg : ContDiffAt ℂ ∞ g 1 :=
    (Q.contDiff.comp (P.contDiff.prodMk hF)).contDiffAt
  let c := cg.toOpenPartialHomeomorph g dg (by simp)
  refine ⟨c.source,c.open_source,cg.mem_toOpenPartialHomeomorph_source dg (by simp),?_⟩
  intro a b ha hb e
  rw [map_sub,map_sub,sub_left_inj] at e
  apply c.injOn ha hb
  change Q (P (i a),F (i a)) = Q (P (i b),F (i b))
  rw [hg,hg,e]

/-- Parametrize a neighborhood in the zero set by first exponentiating
tangent vectors and then prescribing their linear projections. -/
private theorem exp_patch (h : HolomorphicallyClosed i)
    (P : A →L[ℂ] matrixTangent i) (hp : ∀ v : matrixTangent i, P v.val = v)
    (U : Set A) (hu : IsOpen U) (h₁ : (1 : A) ∈ U) :
    ∃ (O : Set (matrixTangent i)) (b : matrixTangent i → L),
      IsOpen O ∧ 0 ∈ O ∧ ∀ z ∈ O,
      i (b z) ∈ U ∧ P (i (b z) - 1) = z ∧ ContDiffAt ℂ ω (fun w => i (b w)) z := by
  let _ : CompleteSpace A := FiniteDimensional.completeSpace ℂ A
  let _ : CompleteSpace (matrixTangent i) := FiniteDimensional.completeSpace ℂ _
  let S := (matrixTangent i).subtypeL
  let f : matrixTangent i → matrixTangent i := fun x => P (exp (S x) - 1)
  have f₀ : f 0 = 0 := by simp [f]
  have cexp : ContDiff ℂ ω (exp : A → A) := contDiff_iff_contDiffAt.mpr
    fun x => (exp_analytic (𝕂 := ℂ) x).contDiffAt
  have cf : ContDiffAt ℂ ω f 0 :=
    (P.contDiff.comp ((cexp.comp S.contDiff).sub contDiff_const)).contDiffAt
  have d : HasFDerivAt f
      ((ContinuousLinearEquiv.refl ℂ (matrixTangent i)) :
        matrixTangent i →L[ℂ] matrixTangent i) 0 := by
    have dx : HasFDerivAt (exp : A → A) (1 : A →L[ℂ] A) (S 0) := by
      rw [map_zero]
      exact hasFDerivAt_exp_zero
    have dp : P.comp ((1 : A →L[ℂ] A).comp S) =
        ((ContinuousLinearEquiv.refl ℂ (matrixTangent i)) :
        matrixTangent i →L[ℂ] matrixTangent i) := ContinuousLinearMap.ext hp
    rw [← dp]
    exact P.hasFDerivAt.comp 0 ((dx.comp 0 S.hasFDerivAt).sub_const 1)
  let c := cf.toOpenPartialHomeomorph f d (by simp)
  have ct : 0 ∈ c.target := f₀ ▸ cf.image_mem_toOpenPartialHomeomorph_target d (by simp)
  have cd : ContDiffAt ℂ ω c.symm 0 := by
    have c' : ContDiffAt ℂ ω c.symm (f 0) := cf.to_localInverse d (by simp)
    rwa [f₀] at c'
  let a := fun z => exp (S (c.symm z))
  have ca : ContDiffAt ℂ ω a 0 := cexp.contDiffAt.comp _ (S.contDiff.contDiffAt.comp _ cd)
  have ea : a 0 = 1 := by
    have ec : c.symm (f 0) = 0 := c.left_inv
      (cf.mem_toOpenPartialHomeomorph_source d (by simp))
    rw [f₀] at ec
    simp [a,ec]
  choose b hb using fun z => show a z ∈ Set.range i from exp_mem i h (c.symm z).property
  have eb : (fun z => i (b z)) = a := funext hb
  have nb : ∀ᶠ z in 𝓝 0, z ∈ c.target ∧ a z ∈ U ∧ ContDiffAt ℂ ω a z :=
    (c.open_target.eventually_mem ct).and
      ((ca.continuousAt.eventually (hu.eventually_mem (ea.symm ▸ h₁))).and
        (ca.eventually (by simp)))
  obtain ⟨O,hs,ho,h0⟩ := mem_nhds_iff.mp nb
  refine ⟨O,b,ho,h0,?_⟩
  intro z hz
  obtain ⟨hz',hU,hz''⟩ := hs hz
  rw [eb,hb]
  exact ⟨hU,c.right_inv hz',hz''⟩

/-- A matrix subgroup cut out by entire functions carries an analytic
chart at the identity given by a projection onto its tangent space. -/
theorem identityChart [TopologicalSpace L] (hi : Topology.IsEmbedding i)
    (h : HolomorphicallyClosed i) :
    ∃ (c : OpenPartialHomeomorph L (matrixTangent i)) (P : A →L[ℂ] matrixTangent i),
      (1 : L) ∈ c.source ∧ c 1 = 0 ∧ (∀ v : matrixTangent i, P v.val = v) ∧
      (∀ g : L, c g = P (i g - 1)) ∧
      ∀ z ∈ c.target, ContDiffAt ℂ ω (fun w => i (c.symm w)) z := by
  obtain ⟨P,hp⟩ := split_injection (matrixTangent i).subtypeL Subtype.val_injective
  obtain ⟨U,hu,h₁,hsep⟩ := transverse_test i P hp
  obtain ⟨O,b,ho,h₀,hb⟩ := exp_patch i h P hp U hu h₁
  let p : L → matrixTangent i := fun g => P (i g - 1)
  have ep : p 1 = 0 := by simp [p]
  have cp : Continuous p := P.continuous.comp (hi.continuous.sub continuous_const)
  have cb : ContinuousOn b O := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply hi.isInducing.continuousAt_iff.mpr
    exact (hb z hz).2.2.continuousAt
  let c : OpenPartialHomeomorph L (matrixTangent i) :=
    { toFun := p
      invFun := b
      source := i ⁻¹' U ∩ p ⁻¹' O
      target := O
      map_source' := fun _ hx => hx.2
      map_target' := fun z hz => ⟨(hb z hz).1,show p (b z) ∈ O by rw [show p (b z) = z from (hb z hz).2.1]; exact hz⟩
      left_inv' := fun g hg => hi.injective
        (hsep _ _ (hb _ hg.2).1 hg.1 (hb _ hg.2).2.1)
      right_inv' := fun z hz => (hb z hz).2.1
      open_source := (hu.preimage hi.continuous).inter (ho.preimage cp)
      open_target := ho
      continuousOn_toFun := cp.continuousOn
      continuousOn_invFun := cb }
  refine ⟨c,P,?_,ep,hp,fun _ => rfl,fun z hz => (hb z hz).2.2⟩
  exact ⟨show i 1 ∈ U by rwa [map_one],show p 1 ∈ O by rwa [ep]⟩

end ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas

noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas


universe u
variable {L : Type*} [TopologicalSpace L] [Group L] [IsTopologicalGroup L]
    {V : Type u} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private def translate (h : OpenPartialHomeomorph L V) (a : L) :
    OpenPartialHomeomorph L V :=
  (Homeomorph.mulLeft a).symm.toOpenPartialHomeomorph.trans h

private abbrev groupCharts (h : OpenPartialHomeomorph L V) (h₁ : (1 : L) ∈ h.source) :
    ChartedSpace V L where
  atlas := range (translate h)
  chartAt := translate h
  mem_chart_source := by
    intro a
    refine ⟨Set.mem_univ _,?_⟩
    change a⁻¹ * a ∈ h.source
    rwa [inv_mul_cancel]
  chart_mem_atlas a := ⟨a,rfl⟩

omit [Group L] [IsTopologicalGroup L] in
private theorem compatible [ChartedSpace V L]
    (hc : ∀ e ∈ atlas V L, ∀ f ∈ atlas V L, ∀ z ∈ e.target,
      e.symm z ∈ f.source → ContDiffAt ℂ ⊤ (f ∘ e.symm) z) :
    IsManifold 𝓘(ℂ,V) ⊤ L := by
  refine isManifold_of_contDiffOn 𝓘(ℂ,V) ⊤ L ?_
  intro e f he hf z hz
  have hzf : z ∈ e.target ∧ e.symm z ∈ f.source := hz.1
  exact (hc e he f hf z hzf.1 hzf.2).contDiffWithinAt

/-- An identity chart expressed by a linear projection of the matrix entries
translates to an analytic complex Lie group atlas. The homomorphism is holomorphic,
and the translated coordinates have their specified values everywhere. -/
theorem translatedComplexAtlas (h : OpenPartialHomeomorph L V)
    (i : L →* A) (j : A →L[ℂ] A) (hj : ∀ g, j (i g) = i (g⁻¹))
    (h₁ : (1 : L) ∈ h.source) (h₀ : h 1 = 0) (P : A →L[ℂ] V)
    (hc : ∀ g : L, h g = P (i g - 1))
    (hsym : ∀ x ∈ h.target, ContDiffAt ℂ ⊤ (fun z => i (h.symm z)) x) :
    ∃ c : ChartedSpace V L,
      letI : ChartedSpace V L := c
      LieGroup 𝓘(ℂ,V) ⊤ L ∧
      ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,A) ⊤ (fun g => i g) ∧
      (∀ g : L, chartAt V g g = 0) ∧
      ∀ g y : L, chartAt V g y = P (i (g⁻¹ * y) - 1) := by
  let _ : ChartedSpace V L := groupCharts h h₁
  have readCoord {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]
      (a : L) (f : X → L) (x : X) (hs : ContDiffAt ℂ ⊤ (fun z => i (f z)) x) :
      ContDiffAt ℂ ⊤ (fun z => chartAt V a (f z)) x := by
    have he : (fun z => chartAt V a (f z)) =
        P ∘ (fun z => i (a⁻¹) * i (f z) - 1) := by
      funext z
      change h (a⁻¹ * f z) = P (i (a⁻¹) * i (f z) - 1)
      rw [hc,map_mul]
    rw [he]
    exact P.contDiff.contDiffAt.comp x
      ((contDiffAt_const.mul hs).sub contDiffAt_const)
  have writeCoord (a : L) (x : V) (hx : x ∈ (chartAt V a).target) :
      ContDiffAt ℂ ⊤ (fun z => i ((chartAt V a).symm z)) x := by
    have ht : x ∈ h.target := hx.1
    change ContDiffAt ℂ ⊤ (fun z => i (a * h.symm z)) x
    simp only [map_mul]
    exact contDiffAt_const.mul (hsym x ht)
  have man : IsManifold 𝓘(ℂ,V) ⊤ L := by
    apply compatible
    intro e he f hf z hz _
    obtain ⟨a,rfl⟩ := (show e ∈ range (translate h) from he)
    obtain ⟨b,rfl⟩ := (show f ∈ range (translate h) from hf)
    exact readCoord b (chartAt V a).symm z (writeCoord a z hz)
  have hm : ContMDiff ((𝓘(ℂ,V)).prod (𝓘(ℂ,V))) 𝓘(ℂ,V) ⊤
      (fun p : L × L => p.1 * p.2) := by
    intro p
    let f : V × V → L := fun z => (chartAt V p.1).symm z.1 * (chartAt V p.2).symm z.2
    let x := (chartAt V p.1 p.1,chartAt V p.2 p.2)
    have hs : ContDiffAt ℂ ⊤ (fun z => i (f z)) x := by
      simp only [f,map_mul]
      have hw (a : L) := writeCoord a _ ((chartAt V a).map_source (mem_chart_source V a))
      exact ((hw p.1).comp x contDiffAt_fst).mul ((hw p.2).comp x contDiffAt_snd)
    rw [contMDiffAt_iff]
    exact ⟨continuous_mul.continuousAt,(readCoord (p.1 * p.2) f x hs).contDiffWithinAt⟩
  have hi : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,V) ⊤ (fun a : L => a⁻¹) := by
    intro a
    let f : V → L := fun z => ((chartAt V a).symm z)⁻¹
    let x := chartAt V a a
    have hs : ContDiffAt ℂ ⊤ (fun z => i (f z)) x := by
      have eq : (fun z => i (f z)) = j ∘ (fun z => i ((chartAt V a).symm z)) :=
        funext fun _ => (hj _).symm
      rw [eq]
      exact j.contDiff.contDiffAt.comp x
        (writeCoord a x ((chartAt V a).map_source (mem_chart_source V a)))
    rw [contMDiffAt_iff]
    exact ⟨continuous_inv.continuousAt,(readCoord (a⁻¹) f x hs).contDiffWithinAt⟩
  have hLie : LieGroup 𝓘(ℂ,V) ⊤ L := by
    let _ : IsManifold 𝓘(ℂ,V) ⊤ L := man
    let _ : ContMDiffMul 𝓘(ℂ,V) ⊤ L := ⟨hm⟩
    exact ⟨hi⟩
  have smooth : ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,A) ⊤ (fun g => i g) := by
    intro a
    have ha := mem_chart_source V a
    have hw := writeCoord a _ ((chartAt V a).map_source ha)
    rw [contMDiffAt_iff]
    refine ⟨?_,hw.contDiffWithinAt⟩
    refine (hw.continuousAt.comp (f := chartAt V a) ((chartAt V a).continuousAt ha)).congr ?_
    filter_upwards [(chartAt V a).open_source.mem_nhds ha] with y hy
    exact congrArg i ((chartAt V a).left_inv hy)
  refine ⟨groupCharts h h₁,hLie,smooth,?_,fun g y => hc (g⁻¹ * y)⟩
  intro g
  change h (g⁻¹ * g) = 0
  rw [inv_mul_cancel,h₀]

end ComplexFiberBundle.Geometry.HarmonicMetrics.MatrixAtlas
end
