import NonlinearBKNMorphism.Geometry.Graphs.Correspondence
import NonlinearBKNMorphism.Geometry.KahlerFibrations.FiberwiseKahlerMetric
import NonlinearBKNMorphism.Geometry.Products.Comoment

/-!
# The fiber-product tangent and metric

Use the kernel model of §2 of the first paper on the two given bundles.
The linearized constraint on a pair of tangent vectors is equality of
their actual differentials in the base. We prove the orthogonal-complement
criterion and compatibility with the two total almost complex structures.
-/
open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21
open NzLean.RelativelyKahlerFibrations.Definition42
open NonlinearBKNMorphism.Graphs

namespace NonlinearBKNMorphism.Products

noncomputable section

universe u v v' w z z'

variable {B V W : Type u} {X : Type v} {Z : Type v'} {S : Type w}
  {Y : Type z} {U : Type z'}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (B × V) X] [IsManifold 𝓘(ℝ, B × V) ∞ X]
  [TopologicalSpace Z] [T2Space Z] [SecondCountableTopology Z]
  [ChartedSpace (B × W) Z] [IsManifold 𝓘(ℝ, B × W) ∞ Z]
  [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
  [ChartedSpace B S] [IsManifold 𝓘(ℂ, B) 1 S]
  [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
  [ChartedSpace V Y] [IsManifold 𝓘(ℝ, V) ∞ Y]
  [TopologicalSpace U] [T2Space U] [SecondCountableTopology U]
  [ChartedSpace W U] [IsManifold 𝓘(ℝ, W) ∞ U]
  {P : ComplexFiberBundleOver B V X S Y}
  {Q : ComplexFiberBundleOver B W Z S U}
  (x : {p : X × Z // P.f p.1 = Q.f p.2})

abbrev fiberTangent (P : ComplexFiberBundleOver B V X S Y)
    (Q : ComplexFiberBundleOver B W Z S U) (x : {p : X × Z // P.f p.1 = Q.f p.2}) :=
  LinearMap.ker
    ((bundleD (B := B) (V := V) P.f x.val.1).coprod
      (-(bundleD (B := B) (V := W) Q.f x.val.2)))

abbrev verticalPair (P : ComplexFiberBundleOver B V X S Y)
    (Q : ComplexFiberBundleOver B W Z S U) (x : {p : X × Z // P.f p.1 = Q.f p.2}) :=
  verticalSpace B V P.f x.val.1 × verticalSpace B W Q.f x.val.2

theorem mem_fiberTangent (v : RealT B V x.val.1 × RealT B W x.val.2) :
    v ∈ fiberTangent P Q x ↔
      bundleD (B := B) (V := V) P.f x.val.1 v.1 =
      bundleD (B := B) (V := W) Q.f x.val.2 v.2 := by
  rw [LinearMap.mem_ker]
  change bundleD (B := B) (V := V) P.f x.val.1 v.1 +
    -(bundleD (B := B) (V := W) Q.f x.val.2 v.2) = 0 ↔ _
  rw [← sub_eq_add_neg, sub_eq_zero]

def baseD : fiberTangent P Q x →ₗ[ℝ] B :=
  (bundleD (B := B) (V := V) P.f x.val.1).comp
    ((LinearMap.fst ℝ _ _).comp (fiberTangent P Q x).subtype)

def verticalIncl : verticalPair P Q x →ₗ[ℝ] fiberTangent P Q x where
  toFun a := ⟨(a.1.val,a.2.val), (mem_fiberTangent x _).mpr
    ((LinearMap.mem_ker.mp a.1.property).trans (LinearMap.mem_ker.mp a.2.property).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The relative tangent splitting in the kernel model. -/
def verticalEquiv : verticalPair P Q x ≃ₗ[ℝ] LinearMap.ker (baseD x) where
  toFun a := ⟨verticalIncl x a, a.1.property⟩
  invFun v :=
    (⟨v.val.val.1,v.property⟩,⟨v.val.val.2,LinearMap.mem_ker.mpr
      (((mem_fiberTangent x _).mp v.val.property).symm.trans (LinearMap.mem_ker.mp v.property))⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def pairJ (I : TotalJ P) (K : TotalJ Q) : fiberTangent P Q x →ₗ[ℝ] fiberTangent P Q x where
  toFun a := ⟨(I.J x.val.1 a.val.1,K.J x.val.2 a.val.2), by
    apply (mem_fiberTangent x _).mpr
    rw [I.base, K.base, (mem_fiberTangent x _).mp a.property]⟩
  map_add' _ _ := Subtype.ext (Prod.ext (map_add _ _ _) (map_add _ _ _))
  map_smul' _ _ := Subtype.ext (Prod.ext (map_smul _ _ _) (map_smul _ _ _))

theorem pairJ_square (I : TotalJ P) (K : TotalJ Q) (a : fiberTangent P Q x) :
    pairJ x I K (pairJ x I K a) = -a :=
  Subtype.ext (Prod.ext (I.square _ _) (K.square _ _))

theorem pairJ_base (I : TotalJ P) (K : TotalJ Q) (a : fiberTangent P Q x) :
    baseD x (pairJ x I K a) = Complex.I • baseD x a :=
  I.base _ _

def verticalJ : verticalPair P Q x →ₗ[ℝ] verticalPair P Q x :=
  (P.J x.val.1).prodMap (Q.J x.val.2)

theorem pairJ_vertical (I : TotalJ P) (K : TotalJ Q) (a : verticalPair P Q x) :
    pairJ x I K (verticalIncl x a) = verticalIncl x (verticalJ x a) :=
  Subtype.ext (Prod.ext (I.vertical _ _) (K.vertical _ _))

def pairTheta (t : HiggsTensor P) (r : HiggsTensor Q) : B →ₗ[ℝ] verticalPair P Q x :=
  (t.theta x.val.1).prod (r.theta x.val.2)

theorem pairTheta_complex (t : HiggsTensor P) (r : HiggsTensor Q) (v : B) :
    pairTheta x t r (Complex.I • v) = verticalJ x (pairTheta x t r v) :=
  Prod.ext (t.linear_I _ _) (r.linear_I _ _)

def pairLift (H : Horizontal P) (G : Horizontal Q) : B →ₗ[ℝ] fiberTangent P Q x :=
  ((H.lift x.val.1).prod (G.lift x.val.2)).codRestrict _ fun v =>
    (mem_fiberTangent x _).mpr ((H.base _ v).trans (G.base _ v).symm)

theorem pairLift_base (H : Horizontal P) (G : Horizontal Q) (v : B) :
    baseD x (pairLift x H G v) = v := H.base _ v

def pairMetric (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q) :
    verticalPair P Q x →ₗ[ℝ] verticalPair P Q x →ₗ[ℝ] ℝ :=
  sumForm (g.omegaRel.form x.val.1) (h.omegaRel.form x.val.2)

theorem pairMetric_invariant (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)
    (a b : verticalPair P Q x) :
    pairMetric x g h (verticalJ x a) (verticalJ x b) = pairMetric x g h a b :=
  congrArg₂ (· + ·) (g.omegaRel.invariant _ a.1 b.1) (h.omegaRel.invariant _ a.2 b.2)

theorem pairMetric_alt (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q) :
    (pairMetric x g h).IsAlt := by
  intro a
  rw [pairMetric, sumForm_apply, g.omegaRel.alternating, h.omegaRel.alternating, zero_add]

theorem pairMetric_pos (g : FiberwiseKahlerMetric P) (h : FiberwiseKahlerMetric Q)
    (a : verticalPair P Q x) (ha : a ≠ 0) :
    0 < pairMetric x g h a (verticalJ x a) := by
  have h₁ := (g.kahler _ ⟨x.val.1, rfl⟩).1
  have h₂ := (h.kahler _ ⟨x.val.2, rfl⟩).1
  change 0 < g.omegaRel.form _ a.1 (P.J _ a.1) + h.omegaRel.form _ a.2 (Q.J _ a.2)
  by_cases he : a.1 = 0
  · have hf : a.2 ≠ 0 := fun h => ha (Prod.ext he h)
    simp only [he,map_zero,zero_add]
    exact h₂ a.2 hf
  · by_cases hf : a.2 = 0
    · simp only [hf,map_zero,add_zero]
      exact h₁ a.1 he
    exact add_pos (h₁ a.1 he) (h₂ a.2 hf)

section HorizontalForm

variable (Ω : RealT B V x.val.1 →ₗ[ℝ] RealT B V x.val.1 →ₗ[ℝ] ℝ)
  (η : RealT B W x.val.2 →ₗ[ℝ] RealT B W x.val.2 →ₗ[ℝ] ℝ)

def totalForm : fiberTangent P Q x →ₗ[ℝ] fiberTangent P Q x →ₗ[ℝ] ℝ :=
  (sumForm Ω η).compl₁₂ (fiberTangent P Q x).subtype (fiberTangent P Q x).subtype

theorem product_orthogonal (a : fiberTangent P Q x) :
    (∀ t, totalForm x Ω η a (verticalIncl x t) = 0) ↔
      (∀ v : verticalSpace B V P.f x.val.1, Ω a.val.1 v.val = 0) ∧
      (∀ w : verticalSpace B W Q.f x.val.2, η a.val.2 w.val = 0) := by
  change (∀ t : verticalPair P Q x, Ω a.val.1 t.1.val + η a.val.2 t.2.val = 0) ↔ _
  constructor
  · intro h
    constructor
    · intro v
      simpa using h (v,0)
    · intro w
      simpa using h (0,w)
  · rintro ⟨h,k⟩ t
    rw [h, k, zero_add]

/-- A pair of orthogonal lifts is orthogonal for the sum form. -/
theorem product_horizontal (H : Horizontal P) (G : Horizontal Q)
    (hH : ∀ b (v : verticalSpace B V P.f x.val.1), Ω (H.lift x.val.1 b) v.val = 0)
    (hG : ∀ b (w : verticalSpace B W Q.f x.val.2), η (G.lift x.val.2 b) w.val = 0)
    (b : B) (t : verticalPair P Q x) :
    totalForm x Ω η (pairLift x H G b) (verticalIncl x t) = 0 :=
  (product_orthogonal x Ω η _).mpr ⟨hH b,hG b⟩ t

/-- The product horizontal two-form is the sum of the two horizontal
forms evaluated on the same base arguments. -/
theorem product_horizontal_form (H : Horizontal P) (G : Horizontal Q) (u v : B) :
    totalForm x Ω η (pairLift x H G u) (pairLift x H G v) =
      Ω (H.lift x.val.1 u) (H.lift x.val.1 v) + η (G.lift x.val.2 u) (G.lift x.val.2 v) := rfl

end HorizontalForm
end
end NonlinearBKNMorphism.Products
