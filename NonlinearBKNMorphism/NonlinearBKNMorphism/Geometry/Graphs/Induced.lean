import NonlinearBKNMorphism.Geometry.Graphs.Correspondence

/-!
# Induced tensors along a sub-fibration

Li–Sheng, §6.3, `prop:subfib_as_morphism`.  Here the source projection is
itself a bundle. The constructions are on tangent fibers, with the source
data uniquely determined by the immersion. Integrability and regularity are
separate issues from these first-order formulas.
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

section Linear

variable {E D A : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup D] [Module ℝ D]
  [AddCommGroup A] [Module ℝ A]

/-- Restrict to the image before inverting the injective differential. -/
private def preimageMap (f : E →ₗ[ℝ] D) (hf : Function.Injective f) (g : A →ₗ[ℝ] D)
    (hg : ∀ a, g a ∈ LinearMap.range f) : A →ₗ[ℝ] E :=
  (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp (g.codRestrict _ hg)

private theorem apply_preimageMap (f : E →ₗ[ℝ] D) (hf : Function.Injective f)
    (g : A →ₗ[ℝ] D) (hg : ∀ a, g a ∈ LinearMap.range f) (a : A) :
    f (preimageMap f hf g hg a) = g a :=
  congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨g a, hg a⟩)

private theorem split_sub_mem (L : Submodule ℝ D) {a b : D}
    (h₁ : a - b ∈ L) (h₂ : a + b ∈ L) : a ∈ L ∧ b ∈ L := by
  have ha := L.add_mem h₂ h₁
  have hb := L.sub_mem h₂ h₁
  rw [show a + b + (a - b) = (2 : ℝ) • a by rw [two_smul]; abel] at ha
  rw [show a + b - (a - b) = (2 : ℝ) • b by rw [two_smul]; abel] at hb
  exact ⟨(L.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp ha,
    (L.smul_mem_iff (by norm_num : (2 : ℝ) ≠ 0)).mp hb⟩

end Linear

namespace SmoothMorphism

variable (F : SmoothMorphism P Q) (I : TotalJ P) (K : TotalJ Q)
  (η : HiggsTensor Q) (H : Horizontal P) (G : Horizontal Q)

/-- The immersion hypothesis along the fibers. -/
def FiberImmersion : Prop := ∀ x, Function.Injective (F.dv x)

/-- As in §5, vertical injectivity implies total injectivity over a fixed base. -/
theorem immersion (hi : F.FiberImmersion) (x : X) : Function.Injective (F.d x) := by
  intro a b h
  have hz : F.d x (a - b) = 0 := by rw [map_sub, h, sub_self]
  have hv : a - b ∈ verticalSpace B V P.f x := by
    rw [LinearMap.mem_ker, ← F.d_over, hz, map_zero]
  have he : F.dv x ⟨a - b, hv⟩ = F.dv x 0 := by
    rw [map_zero]
    exact Subtype.ext hz
  exact sub_eq_zero.mp (congrArg Subtype.val (hi x he))

/-- Vanishing of the normal D'' derivative relative to the natural
structure on the source, expressed as membership in the tangent image. -/
def HiggsTangent : Prop :=
  ∀ x a, F.dbar I K x a -
    η.theta (F.map x) (bundleD (B := B) (V := V) P.f x a) ∈ LinearMap.range (F.dv x)

theorem higgsTangent_split (hf : F.FiberwiseHolomorphic) :
    F.HiggsTangent I K η ↔
      (∀ x a, F.dbar I K x a ∈ LinearMap.range (F.dv x)) ∧
      (∀ x a, η.theta (F.map x) (bundleD (B := B) (V := V) P.f x a) ∈
        LinearMap.range (F.dv x)) := by
  constructor
  · intro h
    have hs (x : X) (a : RealT B V x) : F.dbar I K x a ∈ LinearMap.range (F.dv x) ∧
        η.theta (F.map x) (bundleD (B := B) (V := V) P.f x a) ∈
          LinearMap.range (F.dv x) := by
      refine split_sub_mem _ (h x a) ?_
      obtain ⟨b,hb⟩ := h x (I.J x a)
      refine ⟨P.J x b, ?_⟩
      rw [hf x, hb, F.dbar_antilinear, I.base, η.linear_I, map_sub, map_neg,
        Q.square, Q.square, neg_neg, sub_neg_eq_add]
    exact ⟨fun x a => (hs x a).1, fun x a => (hs x a).2⟩
  · rintro ⟨hd,ht⟩ x a
    exact (LinearMap.range _).sub_mem (hd x a) (ht x a)

/-- The (0,1) defect takes values in the tangent image exactly when
the ambient almost complex structure preserves the image of Du. -/
theorem dbarTangent_iff :
    (∀ x a, F.dbar I K x a ∈ LinearMap.range (F.dv x)) ↔
      (∀ x a, K.J (F.map x) (F.d x a) ∈ LinearMap.range (F.d x)) := by
  constructor
  · intro h x a
    obtain ⟨b,hb⟩ := h x (I.J x a)
    have e := congrArg Subtype.val hb
    change F.d x b.val = (2 : ℝ)⁻¹ •
      (F.d x (I.J x a) + K.J (F.map x) (F.d x (I.J x (I.J x a)))) at e
    rw [I.square, map_neg, map_neg, ← sub_eq_add_neg] at e
    refine ⟨I.J x a - (2 : ℝ) • b.val, ?_⟩
    rw [map_sub, map_smul, e, smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0), sub_sub_cancel]
  · intro h x a
    obtain ⟨b,hb⟩ := h x (I.J x a)
    have eq : F.d x ((2 : ℝ)⁻¹ • (a + b)) = (F.dbar I K x a).val := by
      rw [map_smul, map_add, hb]
      rfl
    have hv : (2 : ℝ)⁻¹ • (a + b) ∈ verticalSpace B V P.f x := by
      rw [LinearMap.mem_ker, ← F.d_over, eq]
      exact (F.dbar I K x a).property
    exact ⟨⟨_,hv⟩,Subtype.ext eq⟩

/-- The induced structure `(Du)⁻¹ J Du` on the source. -/
def inducedJ (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (hj : ∀ x a, K.J (F.map x) (F.d x a) ∈ LinearMap.range (F.d x)) : TotalJ P :=
  let J' := fun x => preimageMap (F.d x) (F.immersion hi x)
    ((K.J (F.map x)).comp (F.d x)) (hj x)
  have eq (x : X) (a : RealT B V x) : F.d x (J' x a) = K.J (F.map x) (F.d x a) :=
    apply_preimageMap _ _ _ _ a
  { J := J'
    square := by
      intro x a
      apply F.immersion hi x
      rw [eq, eq, K.square, map_neg]
    vertical := by
      intro x a
      apply F.immersion hi x
      rw [eq, ← dv_val, K.vertical, ← hf x, dv_val]
    base := by
      intro x a
      rw [← F.d_over, eq, K.base, F.d_over] }

theorem inducedJ_pseudoholomorphic (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (hj : ∀ x a, K.J (F.map x) (F.d x a) ∈ LinearMap.range (F.d x)) :
    F.Pseudoholomorphic (F.inducedJ K hi hf hj) K :=
  fun x a => apply_preimageMap (F.d x) (F.immersion hi x)
    ((K.J (F.map x)).comp (F.d x)) (hj x) a

/-- The real tangent version of the correction of the natural Dolbeault
operator. Here `b = (Dᵛu)⁻¹ (∂̄u)(a)`. -/
theorem inducedJ_correction (I' : TotalJ P) (hi : F.FiberImmersion)
    (hp : F.Pseudoholomorphic I' K) (x : X) (a : RealT B V x)
    (b : verticalSpace B V P.f x) (hb : F.dv x b = F.dbar I K x a) :
    I'.J x a = I.J x a + (2 : ℝ) • (P.J x b).val := by
  apply F.immersion hi x
  rw [hp x, map_add, map_smul, ← I'.vertical, hp x, ← dv_val, hb]
  simp only [dbar, map_smul, map_add, K.square, smul_inv_smul₀
    (by norm_num : (2 : ℝ) ≠ 0)]
  abel

/-- Pull back the ambient Higgs field through the injective vertical differential. -/
def inducedHiggs (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic)
    (ht : ∀ x b, η.theta (F.map x) b ∈ LinearMap.range (F.dv x)) : HiggsTensor P where
  theta x := preimageMap (F.dv x) (hi x) (η.theta (F.map x)) (ht x)
  linear_I x b := by
    apply hi x
    rw [apply_preimageMap, η.linear_I, hf x, apply_preimageMap]

/-- Existence and uniqueness of the two induced source tensors. The lifting
`H` is used only for the surjectivity of the tangent map of the source. -/
theorem higgsTangent_iff_existsUnique (H : Horizontal P)
    (hi : F.FiberImmersion) (hf : F.FiberwiseHolomorphic) :
    F.HiggsTangent I K η ↔ ∃! data : TotalJ P × HiggsTensor P,
      F.IsHiggs data.1 K data.2 η := by
  rw [F.higgsTangent_split I K η hf, F.dbarTangent_iff]
  constructor
  · rintro ⟨hj,ht⟩
    have ht' (x : X) (b : B) : η.theta (F.map x) b ∈ LinearMap.range (F.dv x) := by
      simpa only [H.base] using ht x (H.lift x b)
    let J' := F.inducedJ K hi hf hj
    let θ := F.inducedHiggs η hi hf ht'
    have hp : F.Pseudoholomorphic J' K := F.inducedJ_pseudoholomorphic K hi hf hj
    have he (x : X) (b : B) : F.dv x (θ.theta x b) = η.theta (F.map x) b :=
      apply_preimageMap (F.dv x) (hi x) (η.theta (F.map x)) (ht' x) b
    refine ⟨(J',θ), ⟨hp,he⟩, ?_⟩
    rintro ⟨J₁,θ₁⟩ ⟨hp₁,he₁⟩
    have j : J₁.J = J'.J := by
      funext x
      exact LinearMap.ext (fun a => F.immersion hi x ((hp₁ x a).trans (hp x a).symm))
    have e : θ₁.theta = θ.theta := by
      funext x
      exact LinearMap.ext (fun b => hi x ((he₁ x b).trans (he x b).symm))
    apply Prod.ext
    · exact TotalJ.mk.injEq _ _ _ _ _ _ _ _ |>.mpr j
    · exact HiggsTensor.mk.injEq _ _ _ _ |>.mpr e
  · rintro ⟨⟨J',θ⟩, ⟨hp,he⟩, _⟩
    exact ⟨fun x a => ⟨J'.J x a, hp x a⟩,
      fun x a => ⟨θ.theta x _, he x _⟩⟩

/-- Vanishing of the normal covariant derivative for the ambient lift. -/
def FlatTangent : Prop :=
  ∀ x a, ∃ w : verticalSpace B V P.f x, F.d x a -
    G.lift (F.map x) (bundleD (B := B) (V := V) P.f x a) = F.d x w.val

theorem flatTangent_iff_existsUnique (H : Horizontal P) (hi : F.FiberImmersion) :
    F.FlatTangent G ↔ ∃! H' : Horizontal P, F.IsFlat H' G := by
  constructor
  · intro h
    have hr (x : X) (b : B) : G.lift (F.map x) b ∈ LinearMap.range (F.d x) := by
      obtain ⟨w,hw⟩ := h x (H.lift x b)
      rw [H.base] at hw
      exact ⟨H.lift x b - w.val, by rw [map_sub, ← hw, sub_sub_cancel]⟩
    let L := fun x => preimageMap (F.d x) (F.immersion hi x) (G.lift (F.map x)) (hr x)
    have he (x : X) (b : B) : F.d x (L x b) = G.lift (F.map x) b :=
      apply_preimageMap _ _ _ _ _
    let H' : Horizontal P :=
      ⟨L, fun x b => by rw [← F.d_over, he, G.base]⟩
    refine ⟨H', he, ?_⟩
    intro H₁ h₁
    have e : H₁.lift = H'.lift := by
      funext x
      exact LinearMap.ext (fun b => F.immersion hi x ((h₁ x b).trans (he x b).symm))
    exact Horizontal.mk.injEq _ _ _ _ |>.mpr e
  · rintro ⟨H',h,_⟩ x a
    let b := bundleD (B := B) (V := V) P.f x a
    have hv : a - H'.lift x b ∈ verticalSpace B V P.f x := by
      rw [LinearMap.mem_ker, map_sub, H'.base, sub_self]
    exact ⟨⟨_,hv⟩, by change _ = F.d x (a - H'.lift x b); rw [map_sub, h x]⟩

end SmoothMorphism

end

end NonlinearBKNMorphism.Graphs
