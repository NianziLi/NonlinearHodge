import NonlinearBKNMorphism.Geometry.Coupling.Realization

/-!
# Dependence of the coupling form on the choice of extension

We work in a product bundle represented by a continuous linear projection
and a continuous linear section. The lifts themselves may vary nonlinearly.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open VectorField Set
open scoped ContDiff

variable {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

theorem add_left_two (Ω : TwoForm T) (u v w : T) :
    Ω ![u + v, w] = Ω ![u,w] + Ω ![v,w] := by
  have t (x : T) : Function.update ![u,w] 0 x = ![x,w] := by
    funext i
    fin_cases i <;> simp
  simpa only [t] using Ω.map_update_add ![u,w] 0 u v

/-- A closed horizontal form is constant in every affine fiber direction.
Here the vertical vector V belongs to the kernel of the projection. -/
theorem derivative_basic (π : T →L[ℝ] B) {δ : T → TwoForm T}
    (hd : Differentiable ℝ δ) (hc : ∀ x, extDeriv δ x = 0)
    (hh : ∀ x u v, π v = 0 → δ x ![u,v] = 0) (a b x V : T) (hV : π V = 0) :
    fderiv ℝ (fun y => δ y ![a,b]) x V = 0 := by
  have q := minimal_coupling (H := fun _ => a) (K := fun _ => b) π
    (hd x) (hc x) (differentiableAt_const a) (differentiableAt_const b)
    (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
    (Filter.Eventually.of_forall fun y => hh y a)
    (Filter.Eventually.of_forall fun y => hh y b) V hV
  refine q.trans ((δ x).map_coord_zero 0 ?_)
  change lieBracket ℝ (fun _ => a) (fun _ => b) x = 0
  rw [lieBracket, fderiv_fun_const, fderiv_fun_const]
  exact sub_self _

theorem constant_basic (π : T →L[ℝ] B) {δ : T → TwoForm T}
    (hd : Differentiable ℝ δ) (hc : ∀ x, extDeriv δ x = 0)
    (hh : ∀ x u v, π v = 0 → δ x ![u,v] = 0) (a b x y : T) (hxy : π x = π y) :
    δ x ![a,b] = δ y ![a,b] := by
  let i : ℝ → T := fun r => r • (x - y) + y
  let f : T → ℝ := fun z => δ z ![a,b]
  have hi : Differentiable ℝ i :=
    (differentiable_id.smul (differentiable_const (x-y))).add (differentiable_const y)
  have proj (r : ℝ) : π (i r) = π y := by
    simp [i, map_add, map_smul, map_sub, hxy]
  have hf : Differentiable ℝ f := fun z =>
    pairing_differentiable (hd z) (differentiableAt_const a) (differentiableAt_const b)
  have d0 (r : ℝ) : fderiv ℝ (f ∘ i) r = 0 := by
    rw [fderiv_comp r (hf _) (hi r)]
    apply ContinuousLinearMap.ext
    intro u
    exact derivative_basic π hd hc hh a b _ _
      (derivative_vertical π (hi r) (Filter.Eventually.of_forall proj) u)
  have e := (isLocallyConstant_of_fderiv_eq_zero (hf.comp hi) d0).apply_eq_of_preconnectedSpace 1 0
  simpa [i,f] using e

/-- The canonical candidate on the base, obtained by pulling back
along a section σ. -/
def descend (σ : B →L[ℝ] T) (δ : T → TwoForm T) (b : B) : TwoForm B :=
  (δ (σ b)).compContinuousLinearMap σ

theorem descend_closed (σ : B →L[ℝ] T) {δ : T → TwoForm T}
    (hd : Differentiable ℝ δ) (hc : ∀ x, extDeriv δ x = 0) (b : B) :
    extDeriv (descend σ δ) b = 0 := by
  have h := extDeriv_pullback (f := σ) (x := b) (hd _) σ.contDiff.contDiffAt le_rfl
  simp only [σ.fderiv, hc] at h
  refine h.trans ?_
  exact ContinuousAlternatingMap.ext fun _ => rfl

theorem descends (π : T →L[ℝ] B) (σ : B →L[ℝ] T) (split : ∀ b, π (σ b) = b)
    {δ : T → TwoForm T}
    (hd : Differentiable ℝ δ) (hc : ∀ x, extDeriv δ x = 0)
    (hh : ∀ x u v, π v = 0 → δ x ![u,v] = 0) (x a b : T) :
    δ x ![a,b] = descend σ δ (π x) ![π a,π b] := by
  have h (u v : T) : δ x ![u,v] = δ x ![σ (π u),v] := by
    have h0 : δ x ![u - σ (π u), v] = 0 := by
      rw [swap_two, hh x v _ (by rw [map_sub, split, sub_self]), neg_zero]
    have eq := add_left_two (δ x) (u - σ (π u)) (σ (π u)) v
    rwa [sub_add_cancel, h0, zero_add] at eq
  rw [h, swap_two, h b, swap_two, neg_neg]
  rw [constant_basic π hd hc hh _ _ x (σ (π x)) (split _).symm]
  have t : σ ∘ ![π a,π b] = ![σ (π a),σ (π b)] := by
    funext i
    fin_cases i <;> rfl
  rw [descend, ContinuousAlternatingMap.compContinuousLinearMap_apply, t]

/-- The difference of two smooth closed extensions with the same vertical
restriction and symplectic connection descends to a unique smooth closed
two-form. This is the product-chart case of the descent lemma. -/
theorem same_vertical_connection (π : T →L[ℝ] B) (σ : B →L[ℝ] T)
    (split : ∀ b, π (σ b) = b) (H : T → B → T) (lift : ∀ x b, π (H x b) = b)
    (W₀ W₁ : T → TwoForm T)
    (h₀ : ContDiff ℝ ∞ W₀) (h₁ : ContDiff ℝ ∞ W₁)
    (c₀ : ∀ x, extDeriv W₀ x = 0) (c₁ : ∀ x, extDeriv W₁ x = 0)
    (v : ∀ x u v, π u = 0 → π v = 0 → W₀ x ![u,v] = W₁ x ![u,v])
    (orth₀ : ∀ x b v, π v = 0 → W₀ x ![H x b,v] = 0)
    (orth₁ : ∀ x b v, π v = 0 → W₁ x ![H x b,v] = 0) :
    ∃! η : B → TwoForm B, ContDiff ℝ ∞ η ∧ (∀ b, extDeriv η b = 0) ∧
      ∀ x a b, W₁ x ![a,b] - W₀ x ![a,b] = η (π x) ![π a,π b] := by
  let δ := W₁ - W₀
  have smooth : ContDiff ℝ ∞ δ := h₁.sub h₀
  have hd : Differentiable ℝ δ := smooth.differentiable (by simp)
  have hc (x : T) : extDeriv δ x = 0 := by
    have hn : extDeriv (-W₀) x = 0 := by
      simpa [c₀ x] using extDeriv_smul (x := x) (-1 : ℝ) W₀
    unfold δ
    rw [sub_eq_add_neg, extDeriv_add (h₁.differentiable (by simp) x)
      (h₀.differentiable (by simp) x).neg, c₁ x, hn, add_zero]
  have hh (x u w : T) (hw : π w = 0) : δ x ![u,w] = 0 := by
    have h := add_left_two (δ x) (u - H x (π u)) (H x (π u)) w
    rw [sub_add_cancel] at h
    rw [h]
    simp only [δ, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      v x (u - H x (π u)) w (by rw [map_sub, lift, sub_self]) hw,
      orth₀ x (π u) w hw, orth₁ x (π u) w hw]
    ring
  refine ⟨descend σ δ, ⟨?_, descend_closed σ hd hc, descends π σ split hd hc hh⟩, ?_⟩
  · exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin 2) (F := ℝ)
      σ).contDiff.comp (smooth.comp σ.contDiff)
  · rintro η ⟨_, _, hη⟩
    funext b
    apply ContinuousAlternatingMap.ext
    intro w
    have a := hη (σ b) (σ (w 0)) (σ (w 1))
    rw [split, split, split] at a
    have e : ![w 0,w 1] = w := by funext i; fin_cases i <;> rfl
    have f : σ ∘ w = ![σ (w 0),σ (w 1)] := by funext i; fin_cases i <;> rfl
    rw [e] at a
    rw [← a, descend, ContinuousAlternatingMap.compContinuousLinearMap_apply, f]
    rfl

/-- Descent preserves type (1,1) under a complex-linear projection.
The auxiliary splitting σ need not respect the two complex structures. -/
theorem descends_type (π : T →L[ℝ] B) (σ : B →L[ℝ] T) (split : ∀ b, π (σ b) = b)
    (J : T → T → T) (J' : B → B → B) (hol : ∀ x u, π (J x u) = J' (π x) (π u))
    {δ : T → TwoForm T} {η : B → TwoForm B}
    (eq : ∀ x u v, δ x ![u,v] = η (π x) ![π u,π v])
    (typ : ∀ x u v, δ x ![J x u,J x v] = δ x ![u,v]) (b u v : B) :
    η b ![J' b u,J' b v] = η b ![u,v] := by
  have e := typ (σ b) (σ u) (σ v)
  simpa only [eq, hol, split] using e

/-- The corrected pullback depends only on the common vertical restriction,
the connection, and the comoment. -/
theorem corrected_independent {E L Y F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [LieRing L] [LieAlgebra ℂ L] [Module ℝ L]
    [TopologicalSpace Y] [ConnectedSpace Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {d : Direction E L} {R₀ R₁ : LiftPair E T}
    (c₀ : FiberEvaluation d R₀ B F Y) (c₁ : FiberEvaluation d R₁ B F Y)
    (p q : E) (y₀ y₁ : Y) :
    R₀.pull p q - c₀.zeta y₀ = R₁.pull p q - c₁.zeta y₁ := by
  have h₀ := horizontal_identity p q _ _ _ _ R₀.alt R₀.res R₀.left R₀.right
  have h₁ := horizontal_identity p q _ _ _ _ R₁.alt R₁.res R₁.left R₁.right
  rw [c₀.minimal y₀] at h₀
  rw [c₁.minimal y₁] at h₁
  unfold LiftPair.pull
  linarith

end NonlinearBKNMorphism.Coupling
