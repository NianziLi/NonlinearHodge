import ComplexFiberBundle.Geometry.HodgeVariation.EquivariantRepresentative
import ComplexFiberBundle.Geometry.HodgeVariation.EquivariantSliceGraph
import ComplexFiberBundle.Geometry.HodgeVariation.IntegratedSliceProduct
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {Γ : Type*} [Group Γ] [Fintype Γ]

section Measured

variable {H P M Y : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {K : P →L[ℂ] M}
    {V W B : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup B] [Module ℂ B]

omit [CompleteSpace P] [CompleteSpace M] in
/-- Select linear lifts in the tangent kernel and average them.
An action on the entire measurement space is unnecessary. -/
theorem equivariant_measured_lift
    (ρ : Γ →* (H ≃L[ℂ] H)) (τ : Γ →* (P ≃L[ℂ] P)) (υ : Γ →* (M ≃L[ℂ] M))
    (L : P →L[ℂ] Y) (A : H →ₗ[ℂ] Y)
    (hm : ∀ y, ∃ x, K x = 0 ∧ L x = A y)
    (hon : ∀ g y x, K x = 0 → L x = A y → L (τ g x) = A (ρ g y))
    {f : P → M} (df : HasFDerivAt f K 0)
    (ef : ∀ γ, ∀ᶠ x in 𝓝 0, f (τ γ x) = υ γ (f x)) :
    ∃ T : H →L[ℂ] P, (∀ y, K (T y) = 0) ∧ (∀ y, L (T y) = A y) ∧
      ∀ g y, T (ρ g y) = τ g (T y) := by
  let D := K.toLinearMap.prod L.toLinearMap
  let G := (0 : H →ₗ[ℂ] M).prod A
  have hr (y : H) : G y ∈ D.range := by
    obtain ⟨x,hx,hx'⟩ := hm y
    exact ⟨x,Prod.ext hx hx'⟩
  obtain ⟨t,ht⟩ := Module.projective_lifting_property D.rangeRestrict (G.codRestrict D.range hr)
    (LinearMap.range_eq_top.mp D.range_rangeRestrict)
  let T := t.toContinuousLinearMap
  have he (y) : D (T y) = G y := congrArg Subtype.val (DFunLike.congr_fun ht y)
  have hK (y) : K (T y) = 0 := congrArg Prod.fst (he y)
  have hL (y) : L (T y) = A y := congrArg Prod.snd (he y)
  refine ⟨averagedMap ρ τ T,?_,?_,averagedMap_equivariant ρ τ T⟩
  · intro y
    apply averagedMap_constraint
    intro g
    rw [equivariant_derivative τ υ df ef,hK,map_zero]
  · intro y
    apply averagedMap_constraint
    intro g
    rw [hon g _ _ (hK _) (hL _),ContinuousLinearEquiv.apply_symm_apply]

/-- Integrate normalized representatives, with the stabilizer acting
linearly on their parameters. Only pointwise lifts of the representatives
are required at the high regularity level. -/
theorem integrate_measured_subspace
    (κ : Γ →* (V ≃ₗ[ℂ] V)) (τ : Γ →* (P ≃L[ℂ] P)) (υ : Γ →* (M ≃L[ℂ] M))
    (q : V →ₗ[ℂ] W) (p : V →ₗ[ℂ] B) (r : W →ₗ[ℂ] B) (β : H →ₗ[ℂ] V)
    (hb : Function.Bijective (q.comp β)) (hn : ∀ y, p (β y) = r (q (β y)))
    (hq : ∀ g v w, q v = q w → q (κ g v) = q (κ g w))
    (hp : ∀ g v, p (κ g v) = p v) (hr : ∀ g v, r (q (κ g v)) = r (q v))
    (L : P →L[ℂ] Y) (χ : V →ₗ[ℂ] Y)
    (hm : ∀ v, ∃ x, K x = 0 ∧ L x = χ v)
    (hon : ∀ g v x, K x = 0 → L x = χ v → L (τ g x) = χ (κ g v))
    (hs : Function.Surjective K)
    {f : P → M} (hf : f 0 = 0) (sf : ContDiffAt ℂ 1 f 0) (df : HasFDerivAt f K 0)
    (ef : ∀ γ, ∀ᶠ x in 𝓝 0, f (τ γ x) = υ γ (f x)) :
    ∃ (ρ : Γ →* (H ≃L[ℂ] H)) (β' : H →ₗ[ℂ] V) (T : H →L[ℂ] P) (s : H → P),
      (∀ y, q (β' y) = q (β y)) ∧ (∀ y, p (β' y) = p (β y)) ∧
      (∀ g y, β' (ρ g y) = κ g (β' y)) ∧
      (∀ y, K (T y) = 0) ∧ (∀ y, L (T y) = χ (β' y)) ∧
      (∀ g y, T (ρ g y) = τ g (T y)) ∧
      s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧ (∀ γ, ∀ᶠ y in 𝓝 0, s (ρ γ y) = τ γ (s y)) ∧
      ∃ R : M →L[ℂ] P, (∀ w, K (R w) = w) ∧ (∀ γ w, R (υ γ w) = τ γ (R w)) ∧
        ∀ᶠ z : H × M in 𝓝 0, f (T z.1 + R z.2) = 0 → T z.1 + R z.2 = s z.1 := by
  obtain ⟨ρ,β',hβ,hβ',eβ,-⟩ := normalized_average κ q p r β hb hn hq hp hr
  have hact (g y x) (hx : K x = 0) (hx' : L x = χ (β' y)) :
      L (τ g x) = χ (β' (ρ g y)) := by
    rw [eβ]
    exact hon g _ _ hx hx'
  obtain ⟨T,hT,hm',eT⟩ := equivariant_measured_lift ρ τ υ L (χ.comp β')
    (fun y => hm (β' y)) hact df ef
  obtain ⟨s,h⟩ := integrate_equivariant_subspace ρ τ υ hs hT eT hf sf df ef
  exact ⟨ρ,β',T,s,hβ,hβ',eβ,hT,hm',eT,h⟩

end Measured

section Product

open TwoLevelSlice

variable {E G N : Type} {d : ℕ}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup N] [NormedSpace ℂ N] [CompleteSpace N]
variable {P M : Type} [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P]
    [NormedAddCommGroup M] [NormedSpace ℂ M] [CompleteSpace M]
    {D : E →L[ℂ] N} {U : G →L[ℂ] E}
    {K : P →L[ℂ] M} {j : P →L[ℂ] E} {T : (Fin d → ℂ) →L[ℂ] P}


variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {X : Type*} {q : X} {R : Y → X → Prop} {O : Set Y}

/-- The equivariant high-level graph can be used directly for the local
product with the low-level orbit, with only a linear reparametrization. -/
theorem equivariant_full_product
    (ρ : Γ →* ((Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ)))
    (τ : Γ →* (P ≃L[ℂ] P)) (υ : Γ →* (M ≃L[ℂ] M))
    (I : E →L[ℂ] Y) (L : Y →L[ℂ] E)
    (hl : Function.LeftInverse L I) (ht : range (I.comp U) = closure O)
    (hs : Function.Surjective D) (hi : Function.Injective U)
    (hd : ∀ z, D z = 0 → z ∈ closure (range (U.coprod (j.comp T))))
    (htr : ∀ h, j (T h) ∈ range U → h = 0)
    (hK : Function.Surjective K) (hT : ∀ h, K (T h) = 0)
    (eT : ∀ γ h, T (ρ γ h) = τ γ (T h))
    {F : E → N} (hf : F 0 = 0) (sf : ContDiffAt ℂ 1 F 0) (df : HasFDerivAt F D 0)
    {f : P → M} (hf' : f 0 = 0) (sf' : ContDiffAt ℂ 1 f 0) (df' : HasFDerivAt f K 0)
    (ef : ∀ γ, ∀ᶠ x in 𝓝 0, f (τ γ x) = υ γ (f x))
    {a : G × P → E} (ha : a 0 = 0) (sa : ContDiffAt ℝ 1 a 0)
    (da : ∀ g x, fderiv ℝ a 0 (g,x) = U g + j x)
    (hz : ∀ᶠ x in 𝓝 0, f x.2 = 0 → F (a x) = 0)
    (hr : ∀ᶠ y in 𝓝 0, ∀ x, R y x → I (L y) = y ∧ F (L y) = 0)
    (π : P → X) (hπ : π 0 = q)
    (hq : ∀ᶠ z in 𝓝 0, f z.2 = 0 → ∀ x, R (I (a z)) x → π z.2 = x) :
    ∃ s : (Fin d → ℂ) → P,
      s 0 = 0 ∧ ContDiffAt ℂ 1 s 0 ∧ HasFDerivAt s T 0 ∧
      (∀ᶠ h in 𝓝 0, f (s h) = 0) ∧
      (∀ γ, ∀ᶠ y in 𝓝 0, s (ρ γ y) = τ γ (s y)) ∧
      (∃ R' : M →L[ℂ] P, (∀ w, K (R' w) = w) ∧
        (∀ γ w, R' (υ γ w) = τ γ (R' w)) ∧
        ∀ᶠ p : (Fin d → ℂ) × M in 𝓝 0, f (T p.1 + R' p.2) = 0 → T p.1 + R' p.2 = s p.1) ∧
      ∃ (C : LocalProduct O R q) (u : (Fin C.d → ℂ) ≃L[ℂ] (Fin d → ℂ)),
        ∀ y, C.label y = π (s (u y)) := by
  obtain ⟨s,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    integrate_equivariant_subspace ρ τ υ hK hT eT hf' sf' df' ef
  refine ⟨s,h₀,h₁,h₂,h₃,h₄,h₅,?_⟩
  exact full_product_of_integrated I L hl ht hs hi hd htr hf sf df
    h₀ h₁ h₂ h₃ ha sa da hz hr π hπ hq

end Product

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.SliceChart
end
