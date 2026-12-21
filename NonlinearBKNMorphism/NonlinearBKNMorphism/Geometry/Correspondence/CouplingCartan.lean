import NonlinearBKNMorphism.Geometry.Coupling.Minimal

/-!
# A local criterion for closedness of a coupling form

Use horizontal lifts of constant directions in the base. With two vertical
arguments, closedness follows from preservation of the fiber form. For a
single vertical argument Cartan's formula is the Hamiltonian equation for
the curvature. For three horizontal arguments it is the cyclic identity
for the curvature potential.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open Filter VectorField
open scoped Topology

variable {B T : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A trilinear alternating map is determined by its horizontal and
vertical components. -/
theorem zero_of_triples (π : T →L[ℝ] B) (H : B → T) (hπ : ∀ a, π (H a) = a)
    (W : T [⋀^Fin 3]→L[ℝ] ℝ)
    (hvv : ∀ u v w, π v = 0 → π w = 0 → W ![u,v,w] = 0)
    (hhv : ∀ a b v, π v = 0 → W ![H a,H b,v] = 0)
    (hhh : ∀ a b c, W ![H a,H b,H c] = 0) : W = 0 := by
  have sw (u v w : T) : W ![u,v,w] = -W ![v,u,w] := by
    have e : ![u,v,w] = ![v,u,w] ∘ Equiv.swap (0 : Fin 3) 1 := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact W.toAlternatingMap.map_swap _ (by decide : (0 : Fin 3) ≠ 1)
  have st (u v w : T) : W ![u,v,w] = -W ![u,w,v] := by
    have e : ![u,v,w] = ![u,w,v] ∘ Equiv.swap (1 : Fin 3) 2 := by
      funext i; fin_cases i <;> rfl
    rw [e]
    exact W.toAlternatingMap.map_swap _ (by decide : (1 : Fin 3) ≠ 2)
  have replace (u v w : T) (h : W ![u,v,w - H (π w)] = 0) :
      W ![u,v,w] = W ![u,v,H (π w)] := by
    have e (a : T) : Function.update ![u,v,w] (2 : Fin 3) a = ![u,v,a] := by
      funext i; fin_cases i <;> simp
    have he := W.map_update_sub ![u,v,w] 2 w (H (π w))
    rw [e,e,e,h] at he
    exact sub_eq_zero.mp he.symm
  have hv (w : T) : π (w - H (π w)) = 0 := by rw [map_sub,hπ,sub_self]
  have h₁ (a : B) (v w : T) (hw : π w = 0) : W ![H a,v,w] = 0 := by
    rw [st,replace _ _ v (hvv _ _ _ hw (hv v)),st _ _ (H _),hhv _ _ _ hw,neg_zero,neg_zero]
  have h₂ (u v w : T) (hw : π w = 0) : W ![u,v,w] = 0 := by
    rw [st,replace _ _ v (hvv _ _ _ hw (hv v)),st _ _ (H _),sw _ (H _),h₁ _ _ _ hw]
    simp
  have h₃ (a : B) (v w : T) : W ![H a,v,w] = 0 := by
    rw [replace _ _ w (h₂ _ _ _ (hv w)),st,replace _ _ v (h₂ _ _ _ (hv v)),hhh,neg_zero]
  apply ContinuousAlternatingMap.ext
  intro r
  have er : r = ![r 0,r 1,r 2] := by funext i; fin_cases i <;> rfl
  change W r = 0
  rw [er,replace _ _ _ (h₂ _ _ _ (hv _)),st,sw,h₃,neg_zero,neg_zero]

/-- The local construction of a closed two-form from a mixed-closed
orthogonal extension and the curvature potential. All equations here
refer to the *corrected* form, which pairs lifts as minus the potential. -/
theorem closed_of_curvature_potential (π : T →L[ℝ] B) (x : T)
    (W : T → TwoForm T) (H : B → T → T) (M : B → B → T → ℝ)
    (hW : DifferentiableAt ℝ W x) (hH : ∀ a, DifferentiableAt ℝ (H a) x)
    (proj : ∀ a, ∀ᶠ y in 𝓝 x, π (H a y) = a)
    (orth : ∀ a, ∀ᶠ y in 𝓝 x, ∀ v, π v = 0 → W y ![H a y,v] = 0)
    (pot : ∀ a b, pairing W (H a) (H b) =ᶠ[𝓝 x] -(M a b))
    (mix : ∀ u v w, π v = 0 → π w = 0 → extDeriv W x ![u,v,w] = 0)
    (ham : ∀ a b v, π v = 0 → fderiv ℝ (M a b) x v =
      -W x ![lieBracket ℝ (H a) (H b) x,v])
    (cyclic : ∀ a b c, fderiv ℝ (M b c) x (H a x) =
      -fderiv ℝ (M a b) x (H c x) + fderiv ℝ (M a c) x (H b x)) :
    extDeriv W x = 0 := by
  have hz (a b : B) (v : T) :
      fderiv ℝ (pairing W (H a) (H b)) x v = -fderiv ℝ (M a b) x v := by
    rw [(pot a b).fderiv_eq,fderiv_neg]
    rfl
  have swap (a : B) (v : T) (hv : π v = 0) : W x ![v,H a x] = 0 := by
    rw [swap_two,(orth a).self_of_nhds v hv,neg_zero]
  apply zero_of_triples π (fun a => H a x) (fun a => (proj a).self_of_nhds) _ mix
  · intro a b v hv
    let V := fun _ : T => v
    have hd : DifferentiableAt ℝ V x := differentiableAt_const _
    have he : ∀ᶠ y in 𝓝 x, π (V y) = 0 := .of_forall fun _ => hv
    have h₁ (i : B) : pairing W (H i) V =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      (orth i).mono fun _ h => h v hv
    have h₂ (i j : B) : W x ![lieBracket ℝ (H i) V x,H j x] = 0 :=
      swap _ _ (bracket_vertical π (hH i) hd (proj i) he)
    change extDeriv W x ![H a x,H b x,V x] = 0
    rw [cartan_two hW (hH a) (hH b) hd,(h₁ a).fderiv_eq,(h₁ b).fderiv_eq,
      fderiv_fun_const,hz,ham a b (V x) hv,h₂,h₂]
    simp
  · intro a b c
    have h₃ (i j k : B) : W x ![lieBracket ℝ (H i) (H j) x,H k x] = 0 :=
      swap _ _ (bracket_vertical π (hH i) (hH j) (proj i) (proj j))
    rw [cartan_two hW (hH a) (hH b) (hH c),h₃,h₃,h₃,hz,hz,hz,cyclic a b c]
    ring

end NonlinearBKNMorphism.Coupling
