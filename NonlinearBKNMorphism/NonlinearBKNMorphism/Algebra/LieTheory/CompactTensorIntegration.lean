import NonlinearBKNMorphism.Algebra.LieTheory.CompactDerivedKillingForm
import NonlinearBKNMorphism.Algebra.LieTheory.SimplyConnectedRealFormIntegration
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
Li–Sheng, Associated bundles, Definition 2.34, line 1051.
The real tensor inclusion specifies the compact form in the simply
connected complex integration. The resulting linear equivalence keeps
track of the bracket needed for real Lie group integration.
-/

noncomputable section
open Set Filter Topology LieAlgebra
open scoped Manifold ContDiff TensorProduct
open NonlinearHodge.PaperGeometry
open NzLean.Algebra.SemisimpleAdjointCovering
open NzLean.Algebra.CompactFormPolarRetraction

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace ComplexFiberBundle.Algebra.LieGroups.CentralCover
open ComplexFiberBundle.Algebra.LieGroups.SimplyConnectedIntegration
open ComplexFiberBundle.Algebra.LieGroups.CompactIntegration

universe u

/-- The integrated model, retaining the identification of its compact
real form with the given real Lie algebra. -/
def CompactModel (M : Type u) [LieRing M] [LieAlgebra ℝ M] : Prop :=
  ∃ (S : ComplexManifold.{u}) (_ : Group S.carrier)
    (_ : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier),
    letI : IsTopologicalGroup S.carrier := {
      continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous
      continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous }
    letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
    letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
    ConnectedSpace S.carrier ∧ SimplyConnectedSpace S.carrier ∧
    SemisimpleAtIdentity S ∧
    ∃ (B : S.model →L[ℂ] S.model →L[ℂ] S.model)
      (V : Submodule ℝ S.model) (P : Subgroup S.carrier) (e : M ≃ₗ[ℝ] V),
      (∀ x y : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier,
        B x y = (⁅x,y⁆ : GroupLieAlgebra 𝓘(ℂ,S.model) S.carrier)) ∧
      RealForm B V ∧ CompactRealization S B V P ∧ SimplyConnectedSpace P ∧
      ∀ x y : M, (e ⁅x,y⁆).val = B (e x).val (e y).val

private lemma realScalar {A : Type*} [AddCommGroup A] [Module ℝ A]
    [Module ℂ A] [IsScalarTower ℝ ℂ A] (r : ℝ) (x : A) :
    (algebraMap ℝ ℂ r) • x = r • x := by
  have he : algebraMap ℝ ℂ r = r • (1 : ℂ) := by rw [Algebra.smul_def,mul_one]
  rw [he,smul_assoc,one_smul]

private theorem modelOfComplex (M L : Type u) [LieRing M] [LieAlgebra ℝ M]
    [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    [LieAlgebra.IsSemisimple ℂ L] (i : M → L)
    (ha : ∀ x y : M, i (x+y) = i x + i y)
    (hs : ∀ (r : ℝ) (x : M), i (r • x) = (algebraMap ℝ ℂ r) • i x)
    (hb : ∀ x y : M, i ⁅x,y⁆ = ⁅i x,i y⁆)
    (hp : Function.Bijective (fun p : M × M => i p.1 + Complex.I • i p.2))
    (hreal : ∀ x y : M, (killingForm ℂ L (i x) (i y)).im = 0)
    (hneg : ∀ x : M, x ≠ 0 → (killingForm ℂ L (i x) (i x)).re < 0) :
    CompactModel M := by
  letI := basisNorm L
  letI := basisSpace L
  letI : CompleteSpace L := FiniteDimensional.completeSpace ℂ L
  let a : M →ₗ[ℝ] L := {
    toFun := i
    map_add' := ha
    map_smul' := by
      intro r x
      change i (r • x) = r • i x
      exact (hs r x).trans (realScalar r (i x)) }
  have hin : Function.Injective a := by
    intro x y h
    have he : (x,(0 : M)) = (y,0) := hp.1
      (congrArg (fun z => z + Complex.I • i 0) (show i x = i y from h))
    exact congrArg Prod.fst he
  let U := LinearMap.range a
  let D := SimplyConnectedIntegration.bracketMap L
  have traceEq (x y : L) : kForm D x y = killingForm ℂ L x y := by rfl
  have rf : RealForm D U := by
    constructor
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact ⟨⁅x,y⁆,hb x y⟩
    · intro z
      obtain ⟨⟨x,y⟩,hxy⟩ := hp.2 z
      refine ⟨(⟨a x,⟨x,rfl⟩⟩,⟨a y,⟨y,rfl⟩⟩),hxy.symm,?_⟩
      rintro ⟨⟨_,⟨x',rfl⟩⟩,⟨_,⟨y',rfl⟩⟩⟩ he
      have eq : (x',y') = (x,y) := hp.1 (he.symm.trans hxy.symm)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rfl
    · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      rw [traceEq]
      exact hreal x y
    · rintro _ ⟨x,rfl⟩ hx
      rw [traceEq]
      exact hneg x (fun h => hx (by subst x; exact a.map_zero))
  obtain ⟨S,g,lg,conn,sc,ss,j,B,V,P,hB,hV,form,realized,sP⟩ :=
    integrateCompactRealForm L U rf
  letI : Group S.carrier := g
  letI : LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier := lg
  letI : IsTopologicalGroup S.carrier := {
    continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous
    continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous }
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  let b : M →ₗ[ℝ] S.model := {
    toFun := fun x => j (a x)
    map_add' := by
      intro x y
      exact (congrArg j (map_add a x y)).trans (map_add j (a x) (a y))
    map_smul' := by
      intro r x
      change (j (i (r • x)) : S.model) = r • (j (i x) : S.model)
      rw [hs,map_smul]
      exact realScalar r (j (i x) : S.model) }
  have hv (z : S.model) : z ∈ V ↔ ∃ x : M, b x = z := by
    change z ∈ (V : Set S.model) ↔ _
    rw [hV]
    constructor
    · rintro ⟨t,ht,he⟩
      obtain ⟨x,rfl⟩ := ht
      exact ⟨x,he⟩
    · rintro ⟨x,rfl⟩
      exact ⟨a x,⟨x,rfl⟩,rfl⟩
  let d := b.codRestrict V (fun x => (hv _).mpr ⟨x,rfl⟩)
  have hd : Function.Bijective d := by
    constructor
    · intro x y he
      have eq : j (a x) = j (a y) := congrArg Subtype.val he
      exact hin (j.injective eq)
    · intro v
      obtain ⟨x,hx⟩ := (hv v.val).mp v.property
      exact ⟨x,Subtype.ext hx⟩
  refine ⟨S,g,lg,conn,sc,ss,B,V,P,LinearEquiv.ofBijective d hd,
    hB,form,realized,sP,?_⟩
  intro x y
  change (j (i ⁅x,y⁆) : S.model) = B (j (i x)) (j (i y))
  rw [hb]
  have he : j ⁅i x,i y⁆ = ⁅j (i x),j (i y)⁆ := j.map_lie'
  exact he.trans (hB _ _).symm

/-- Convert the tensor description of the compact form into the prescribed
real subspace for simply connected integration. -/
theorem compactTensorModel (M : Type u) [LieRing M] [LieAlgebra ℝ M]
    [FiniteDimensional ℝ M] (h : CompactTensorRealForm M) : CompactModel M := by
  letI := complexTensorLieRing M
  letI := complexTensorLieAlgebra M
  obtain ⟨ss,hc,hl,hp,hk,hn⟩ := h
  letI : LieAlgebra.IsSemisimple ℂ (ℂ ⊗[ℝ] M) := ss
  let t : M →ₗ[ℝ] (ℂ ⊗[ℝ] M) := TensorProduct.mk ℝ ℂ M (1 : ℂ)
  have eq (x : M) : realTensor M x = t x := by
    apply (TensorProduct.comm ℝ ℂ M).injective
    refine (hc x).trans ?_
    change x ⊗ₜ[ℝ] (1 : ℂ) = TensorProduct.comm ℝ ℂ M ((1 : ℂ) ⊗ₜ[ℝ] x)
    simp only [TensorProduct.comm_tmul]
  refine modelOfComplex M (ℂ ⊗[ℝ] M) (fun x => realTensor M x)
    ?_ ?_ (fun x y => (hl x y).symm) hp ?_ hn
  · intro x y
    rw [eq,eq,eq,map_add]
  · intro r x
    rw [eq,eq,map_smul,realScalar]
  · intro x y
    rw [hk] <;> rfl

/-- An element central in the compact form fixes its real tangent space.
Its complex adjoint fixes the complex span, hence the element is central
in the ambient connected semisimple group. -/
theorem ambientCenter (S : ComplexManifold) [Group S.carrier]
    [LieGroup 𝓘(ℂ,S.model) ⊤ S.carrier] [ConnectedSpace S.carrier]
    (ss : SemisimpleAtIdentity S)
    (B : S.model →L[ℂ] S.model →L[ℂ] S.model) (V : Submodule ℝ S.model)
    (P : Subgroup S.carrier) (form : RealForm B V)
    (realized : CompactRealization S B V P) (u : P)
    (hu : u ∈ Subgroup.center P) : u.val ∈ Subgroup.center S.carrier := by
  letI : IsTopologicalGroup S.carrier := {
    continuous_mul := (contMDiff_mul (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous
    continuous_inv := (contMDiff_inv (I := 𝓘(ℂ,S.model)) (n := ⊤)).continuous }
  letI : LieGroup 𝓘(ℂ,S.model) ∞ S.carrier := inferInstance
  letI : CompleteSpace S.model := FiniteDimensional.completeSpace ℂ S.model
  obtain ⟨F,_,hF,_,_,_,_,_,_,hZ,_⟩ := adjointCovering S ss
  obtain ⟨atlas,lg,hi,hd,_⟩ := realized.2.2.1
  letI : ChartedSpace V P := atlas
  letI : LieGroup 𝓘(ℝ,V) ∞ P := lg
  let c : S.carrier → S.carrier := fun x => MulAut.conj u.val x
  let i : P → S.carrier := P.subtype
  have cs : ContMDiff 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) ∞ c := by
    change ContMDiff 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) ∞
      (fun x : S.carrier => u.val * x * u.val⁻¹)
    exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  have dc : HasMFDerivAt 𝓘(ℂ,S.model) 𝓘(ℂ,S.model) c 1 (F u.val) := by
    rw [hF]
    exact (cs.mdifferentiable (by simp) 1).hasMFDerivAt
  have dr : HasMFDerivAt 𝓘(ℝ,S.model) 𝓘(ℝ,S.model) c (i 1)
      ((F u.val).restrictScalars ℝ) := by
    exact ⟨dc.1,dc.2.restrictScalars ℝ⟩
  have di : MDifferentiableAt 𝓘(ℝ,V) 𝓘(ℝ,S.model) i 1 :=
    hi.mdifferentiable (by simp) 1
  have ec : c ∘ i = i := by
    funext x
    have hx : x * u = u * x := Subgroup.mem_center_iff.mp hu x
    have he : u * x * u⁻¹ = x := by
      rw [← hx,mul_assoc,mul_inv_cancel,mul_one]
    exact congrArg (fun y : P => y.val) he
  have dd := (dr.comp (1 : P) di.hasMFDerivAt).mfderiv
  have fix (v : V) : F u.val v.val = v.val := by
    let T : (P → S.carrier) → S.model := fun g =>
      mfderiv 𝓘(ℝ,V) 𝓘(ℝ,S.model) g 1 v
    have e1 : T (c ∘ i) = F u.val (T i) := DFunLike.congr_fun dd v
    have e2 : T i = v.val := hd v
    exact (congrArg (F u.val) e2.symm).trans
      (e1.symm.trans ((congrArg T ec).trans e2))
  apply (hZ u.val).mp
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨p,hp,_⟩ := form.direct z
  change F u.val z = z
  rw [hp,map_add,map_smul,fix,fix]

end ComplexFiberBundle.Algebra.LieGroups.CentralCover
end
