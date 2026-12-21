import NonlinearBKNMorphism.Geometry.Graphs.Morphism

/-!
# The graph criterion for Higgs and flat morphisms

Li–Sheng, §6.3, `def:Higgs_flat_morphism`, `prop:morphism_subfib_correspondence`.
All formulas use the underlying real tangent bundle. We identify a (1,0)
vertical tangent with its real representative using the fiber complex
structure. The two tests use the actual normal quotient by the differential
of the graph. The proof only needs the pointwise properties of the two
almost complex structures, horizontal lifts and Higgs tensors.
-/

open scoped Manifold ContDiff
open NzLean.DifferentialGeometry.Bundle214
open NzLean.ComplexGeometry.Definition21

namespace NonlinearBKNMorphism.Graphs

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

/-- At each point, an almost complex structure extending the vertical
structure and projecting to the complex structure on the base. -/
structure TotalJ (P : ComplexFiberBundleOver B V X S Y) where
  J : (x : X) → RealT B V x →ₗ[ℝ] RealT B V x
  square : ∀ x a, J x (J x a) = -a
  vertical : ∀ x (a : verticalSpace B V P.f x), J x a.val = (P.J x a).val
  base : ∀ x a, bundleD (B := B) (V := V) P.f x (J x a) =
    Complex.I • bundleD (B := B) (V := V) P.f x a

/-- The real form of a vertical (1,0)-tensor on the base. -/
structure HiggsTensor (P : ComplexFiberBundleOver B V X S Y) where
  theta : (x : X) → B →ₗ[ℝ] verticalSpace B V P.f x
  linear_I : ∀ x b, theta x (Complex.I • b) = P.J x (theta x b)

/-- A family of splittings of the actual tangent map. -/
structure Horizontal (P : ComplexFiberBundleOver B V X S Y) where
  lift : (x : X) → B →ₗ[ℝ] RealT B V x
  base : ∀ x b, bundleD (B := B) (V := V) P.f x (lift x b) = b

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (I : TotalJ P) (K : TotalJ Q)
  (θ : HiggsTensor P) (η : HiggsTensor Q) (H : Horizontal P) (G : Horizontal Q)

/-- The pseudoholomorphicity equation for the map of total spaces. -/
def Pseudoholomorphic : Prop :=
  ∀ x a, F.d x (I.J x a) = K.J (F.map x) (F.d x a)

theorem fiberwise_of_pseudoholomorphic (h : F.Pseudoholomorphic I K) :
    F.FiberwiseHolomorphic := by
  intro x a
  apply Subtype.ext
  rw [dv_val, ← I.vertical, h x, ← dv_val, K.vertical]

/-- Definition of a Higgs morphism, evaluated on all base tangents. -/
def IsHiggs : Prop :=
  F.Pseudoholomorphic I K ∧ ∀ x b, F.dv x (θ.theta x b) = η.theta (F.map x) b

/-- Definition of a flat morphism. No holomorphicity is required. -/
def IsFlat : Prop :=
  ∀ x b, F.d x (H.lift x b) = G.lift (F.map x) b

/-- A flat morphism is equivalently one that preserves horizontal
distributions. The tangent of the base fixes the lift's parameter. -/
theorem flat_iff_horizontal :
    F.IsFlat H G ↔
      ∀ x a, a ∈ LinearMap.range (H.lift x) →
        F.d x a ∈ LinearMap.range (G.lift (F.map x)) := by
  constructor
  · rintro h x _ ⟨b,rfl⟩
    exact ⟨b, (h x b).symm⟩
  · intro h x b
    obtain ⟨c, hc⟩ := h x _ ⟨b,rfl⟩
    have e : c = b := by
      rw [← G.base (F.map x) c, hc, F.d_over, H.base]
    exact hc.symm.trans (congrArg _ e)

/-- The antilinear differential of the second component of the graph,
which is vertical since the projection is pseudoholomorphic. -/
def dbar (x : X) (a : RealT B V x) : verticalSpace B W Q.f (F.map x) :=
  ⟨(2 : ℝ)⁻¹ • (F.d x a + K.J (F.map x) (F.d x (I.J x a))), by
    rw [LinearMap.mem_ker, map_smul, map_add, K.base, F.d_over, F.d_over,
      I.base, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]⟩

theorem dbar_antilinear (x : X) (a : RealT B V x) :
    F.dbar I K x (I.J x a) = -Q.J (F.map x) (F.dbar I K x a) := by
  apply Subtype.ext
  change _ = -(Q.J (F.map x) (F.dbar I K x a)).val
  rw [← K.vertical]
  simp only [dbar, I.square, map_neg, map_add, map_smul, K.square, ← smul_neg, neg_add,
    neg_neg, add_comm]

theorem dbar_zero_iff :
    (∀ x a, F.dbar I K x a = 0) ↔ F.Pseudoholomorphic I K := by
  constructor
  · intro h x a
    have e := congrArg Subtype.val (h x (I.J x a))
    change (2 : ℝ)⁻¹ • (_ + _) = (0 : RealT B W (F.map x)) at e
    rw [I.square, map_neg, map_neg, ← sub_eq_add_neg, smul_eq_zero,
      or_iff_right (by norm_num : (2 : ℝ)⁻¹ ≠ 0), sub_eq_zero] at e
    exact e
  · intro h x a
    apply Subtype.ext
    simp only [dbar, h x, K.square, add_neg_cancel, smul_zero, ZeroMemClass.coe_zero]

/-- The pullback Higgs field modulo the relative tangent of the graph. -/
def thetaNormal (x : X) (b : B) : verticalSpace B W Q.f (F.map x) :=
  normalProjection (F.dv x) (θ.theta x b, η.theta (F.map x) b)

theorem thetaNormal_linear (hf : F.FiberwiseHolomorphic) (x : X) (b : B) :
    F.thetaNormal θ η x (Complex.I • b) = Q.J (F.map x) (F.thetaNormal θ η x b) := by
  simp only [thetaNormal, normalProjection_apply, θ.linear_I, η.linear_I, map_sub, hf x]

/-- In the product splitting, the first component of the antilinear
differential of the graph is zero. The Higgs contribution is subtracted
in both factors. -/
def graphDbarTheta (x : X) (a : RealT B V x) :
    verticalSpace B V P.f x × verticalSpace B W Q.f (F.map x) :=
  let b := bundleD (B := B) (V := V) P.f x a
  (0, F.dbar I K x a) - (θ.theta x b, η.theta (F.map x) b)

theorem graphDbarTheta_normal (x : X) (a : RealT B V x) :
    F.graphDbarTheta I K θ η x a ∈ (F.dv x).graph ↔
      F.dbar I K x a = F.thetaNormal θ η x (bundleD (B := B) (V := V) P.f x a) := by
  rw [← ker_normalProjection, LinearMap.mem_ker, graphDbarTheta, map_sub, sub_eq_zero]
  simp only [thetaNormal, normalProjection_apply, map_zero, sub_zero]

/-- The graph is fiberwise a holomorphic immersion and its D'' derivative
belongs to the relative tangent image, as in §5, `def:higgs_flat_subfib`. -/
def GraphHiggs : Prop :=
  F.GraphFiberImmersion ∧
    ∀ x a, F.graphDbarTheta I K θ η x a ∈ (F.dv x).graph

private theorem eq_zero_of_neg_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : E} (h : -v = v) : v = 0 := by
  have hz : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun w => w + v) h.symm).trans (neg_add_cancel v)
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem graphHiggs_split (h : F.GraphHiggs I K θ η) :
    ∀ x a, F.dbar I K x a = 0 ∧
      F.thetaNormal θ η x (bundleD (B := B) (V := V) P.f x a) = 0 := by
  intro x a
  have e := (F.graphDbarTheta_normal I K θ η x a).mp (h.2 x a)
  have ej := (F.graphDbarTheta_normal I K θ η x _).mp (h.2 x (I.J x a))
  rw [F.dbar_antilinear, I.base, F.thetaNormal_linear θ η
    (F.graph_subfibration_iff.mp h.1), ← e] at ej
  have ez := eq_zero_of_neg_self ej
  have hzero : F.dbar I K x a = 0 := by
    have he := Q.square (F.map x) (F.dbar I K x a)
    rw [ez, map_zero] at he
    exact neg_eq_zero.mp he.symm
  exact ⟨hzero, e.symm.trans hzero⟩

/-- Proposition `prop:morphism_subfib_correspondence` (i). Surjectivity
of the source tangent projection is provided by any horizontal splitting.
The identity itself does not use integrability. -/
theorem higgs_iff_graph (H : Horizontal P) :
    F.IsHiggs I K θ η ↔ F.GraphHiggs I K θ η := by
  constructor
  · rintro ⟨hp,hθ⟩
    refine ⟨F.graph_subfibration_iff.mpr (F.fiberwise_of_pseudoholomorphic I K hp), ?_⟩
    intro x a
    rw [F.graphDbarTheta_normal, (F.dbar_zero_iff I K).mpr hp x a,
      thetaNormal, normalProjection_apply, hθ, sub_self]
  · intro h
    have hs := F.graphHiggs_split I K θ η h
    refine ⟨(F.dbar_zero_iff I K).mp (fun x a => (hs x a).1), ?_⟩
    intro x b
    have ht := (hs x (H.lift x b)).2
    rw [H.base, thetaNormal, normalProjection_apply, sub_eq_zero] at ht
    exact ht.symm

/-- Graph derivative minus the product horizontal lift, as a vertical pair. -/
def graphDu (x : X) (a : RealT B V x) :
    verticalSpace B V P.f x × verticalSpace B W Q.f (F.map x) :=
  let b := bundleD (B := B) (V := V) P.f x a
  (⟨a - H.lift x b, by rw [LinearMap.mem_ker, map_sub, H.base, sub_self]⟩,
   ⟨F.d x a - G.lift (F.map x) b, by
    rw [LinearMap.mem_ker, map_sub, F.d_over, G.base, sub_self]⟩)

theorem graphDu_normal (x : X) (a : RealT B V x) :
    F.graphDu H G x a ∈ (F.dv x).graph ↔
      F.d x (H.lift x (bundleD (B := B) (V := V) P.f x a)) =
        G.lift (F.map x) (bundleD (B := B) (V := V) P.f x a) := by
  rw [LinearMap.mem_graph_iff, Subtype.ext_iff, dv_val]
  simp only [graphDu, map_sub, sub_right_inj, eq_comm]

/-- The graph is a fiberwise holomorphic immersion with vanishing
normal D derivative. -/
def GraphFlat : Prop :=
  F.GraphFiberImmersion ∧ ∀ x a, F.graphDu H G x a ∈ (F.dv x).graph

/-- Proposition `prop:morphism_subfib_correspondence` (ii). -/
theorem flat_iff_graph :
    F.FiberwiseHolomorphic ∧ F.IsFlat H G ↔ F.GraphFlat H G := by
  constructor
  · rintro ⟨hf,h⟩
    exact ⟨F.graph_subfibration_iff.mpr hf, fun x a =>
      (F.graphDu_normal H G x a).mpr (h x _)⟩
  · rintro ⟨hf,h⟩
    refine ⟨F.graph_subfibration_iff.mp hf, fun x b => ?_⟩
    have e := (F.graphDu_normal H G x _).mp (h x (H.lift x b))
    rwa [H.base] at e

end SmoothMorphism

end

end NonlinearBKNMorphism.Graphs
