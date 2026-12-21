import NonlinearBKNMorphism.Geometry.Coupling.GlobalMinimal

/-!
# Mixed closedness in product coordinates

Cartan's formula on two constant vertical fields and the lift of a
constant base field gives precisely the infinitesimal variation of the
vertical restriction. Together with ordinary fiberwise closedness this
controls every triple with two vertical arguments. No condition is
imposed on the horizontal block of the form.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling
open Filter VectorField
open scoped Topology

variable {B V : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

private def verticalField (v : V) : B × V → B × V := fun _ => (0,v)

private theorem verticalField_deriv (v : V) (p : B × V) :
    fderiv ℝ (verticalField v) p = 0 :=
  (hasFDerivAt_const (𝕜 := ℝ) ((0 : B),v) p).fderiv

private theorem vertical_pair_deriv {p : B × V} {W : B × V → TwoForm (B × V)}
    {A : B × V → V →L[ℝ] V →L[ℝ] ℝ}
    (da : DifferentiableAt ℝ A p)
    (res : ∀ᶠ y in 𝓝 p, ∀ v w : V, W y ![(0,v),(0,w)] = A y v w)
    (v w : V) (u : B × V) :
    fderiv ℝ (pairing W (verticalField v) (verticalField w)) p u = fderiv ℝ A p u v w := by
  have h : pairing W (verticalField v) (verticalField w) =ᶠ[𝓝 p] fun y => A y v w :=
    res.mono fun _ hy => hy v w
  have hd := (da.hasFDerivAt.clm_apply (hasFDerivAt_const v p)).clm_apply
    (hasFDerivAt_const w p)
  rw [h.fderiv_eq, hd.fderiv]
  simp

/-- The component of the exterior derivative with three vertical slots. -/
theorem vertical_cartan (p : B × V) (W : B × V → TwoForm (B × V))
    (A : B × V → V →L[ℝ] V →L[ℝ] ℝ)
    (dw : DifferentiableAt ℝ W p) (da : DifferentiableAt ℝ A p)
    (res : ∀ᶠ y in 𝓝 p, ∀ v w : V, W y ![(0,v),(0,w)] = A y v w)
    (closed : ∀ i j k : V, fderiv ℝ (fun v => A (p.1,v)) p.2 i j k +
      fderiv ℝ (fun v => A (p.1,v)) p.2 j k i +
      fderiv ℝ (fun v => A (p.1,v)) p.2 k i j = 0)
    (i j k : V) : extDeriv W p ![(0,i),(0,j),(0,k)] = 0 := by
  have hc (v : V) : DifferentiableAt ℝ (verticalField v) p := differentiableAt_const _
  have br (v w : V) : lieBracket ℝ (verticalField v) (verticalField w) p = 0 := by
    simp [lieBracket, verticalField_deriv]
  have zero (v : B × V) : W p ![0,v] = 0 := (W p).map_coord_zero 0 rfl
  have flip : pairing W (verticalField i) (verticalField k) =
      -pairing W (verticalField k) (verticalField i) :=
    funext fun y => swap_two _ _ _
  have cart := cartan_two dw (hc i) (hc j) (hc k)
  rw [br, br, br, zero, zero, zero, flip, fderiv_neg, neg_apply,
    vertical_pair_deriv da res, vertical_pair_deriv da res, vertical_pair_deriv da res,
    sub_neg_eq_add, sub_zero, add_zero, sub_zero] at cart
  have h (v : V) : fderiv ℝ (fun t => A (p.1,t)) p.2 v = fderiv ℝ A p (0,v) := by
    have ht := (hasFDerivAt_const (𝕜 := ℝ) p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have ha : HasFDerivAt (fun t => A (p.1,t)) _ p.2 := da.hasFDerivAt.comp p.2 ht
    rw [ha.fderiv]
    rfl
  have hh := closed i j k
  rw [h,h,h] at hh
  exact cart.trans hh

/-- Infinitesimal invariance is the mixed component evaluated on
the chosen lift. The bracket of a lift with a constant vertical vector
is the negative derivative of the lift. -/
theorem lifted_cartan (p : B × V) (W : B × V → TwoForm (B × V))
    (A : B × V → V →L[ℝ] V →L[ℝ] ℝ) (H : B × V → B × V) (b : B)
    (dw : DifferentiableAt ℝ W p) (da : DifferentiableAt ℝ A p)
    (dh : DifferentiableAt ℝ H p)
    (res : ∀ᶠ y in 𝓝 p, ∀ v w : V, W y ![(0,v),(0,w)] = A y v w)
    (orth : ∀ᶠ y in 𝓝 p, ∀ w : V, W y ![H y,(0,w)] = 0)
    (proj : ∀ᶠ y in 𝓝 p, (H y).1 = b)
    (v w : V) :
    extDeriv W p ![H p,(0,v),(0,w)] =
      fderiv ℝ A p (H p) v w + A p (fderiv ℝ H p (0,v)).2 w +
        A p v (fderiv ℝ H p (0,w)).2 := by
  have hc (z : V) : DifferentiableAt ℝ (verticalField z) p := differentiableAt_const _
  have vanish (z : V) : pairing W H (verticalField z) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
    orth.mono fun _ hy => hy z
  have br (z : V) : lieBracket ℝ H (verticalField z) p = -(0,(fderiv ℝ H p (0,z)).2) := by
    have hd : (fderiv ℝ H p (0,z)).1 = 0 :=
      derivative_vertical (ContinuousLinearMap.fst ℝ B V) dh proj (0,z)
    simp only [lieBracket, verticalField_deriv, zero_apply, zero_sub]
    apply congrArg Neg.neg
    exact Prod.ext hd rfl
  have br' : lieBracket ℝ (verticalField v) (verticalField w) p = 0 := by
    simp [lieBracket, verticalField_deriv]
  have neg (a c : B × V) : W p ![-a,c] = -W p ![a,c] :=
    map_neg ((ContinuousAlternatingMap.apply ℝ (B × V) ℝ ![c]).comp (W p).curryLeft) a
  have zero (z : B × V) : W p ![0,z] = 0 := (W p).map_coord_zero 0 rfl
  have cart := cartan_two dw dh (hc v) (hc w)
  rw [vertical_pair_deriv da res, (vanish w).fderiv_eq, (vanish v).fderiv_eq, fderiv_fun_const,
    br, br, br', zero, neg, neg] at cart
  simp only [Pi.zero_apply, zero_apply, sub_zero, add_zero, sub_neg_eq_add,
    verticalField] at cart
  rw [swap_two (W p) (0,(fderiv ℝ H p (0,w)).2) (0,v), neg_neg,
    res.self_of_nhds, res.self_of_nhds] at cart
  exact cart

/-- Mixed closedness from the vertical cyclic sum and preservation
of the vertical form by the orthogonal lifts. -/
theorem mixed_cartan (p : B × V) (W : B × V → TwoForm (B × V))
    (A : B × V → V →L[ℝ] V →L[ℝ] ℝ) (L : B → B × V → B × V)
    (dw : DifferentiableAt ℝ W p) (da : DifferentiableAt ℝ A p)
    (dl : ∀ b, DifferentiableAt ℝ (L b) p)
    (res : ∀ᶠ y in 𝓝 p, ∀ v w : V, W y ![(0,v),(0,w)] = A y v w)
    (orth : ∀ᶠ y in 𝓝 p, ∀ (b : B) (w : V), W y ![L b y,(0,w)] = 0)
    (proj : ∀ᶠ y in 𝓝 p, ∀ b, (L b y).1 = b)
    (closed : ∀ i j k : V, fderiv ℝ (fun v => A (p.1,v)) p.2 i j k +
      fderiv ℝ (fun v => A (p.1,v)) p.2 j k i +
      fderiv ℝ (fun v => A (p.1,v)) p.2 k i j = 0)
    (rate : ∀ b v w, fderiv ℝ A p (L b p) v w + A p (fderiv ℝ (L b) p (0,v)).2 w +
      A p v (fderiv ℝ (L b) p (0,w)).2 = 0)
    (u : B × V) (v w : V) : extDeriv W p ![u,(0,v),(0,w)] = 0 := by
  let z := u.2 - (L u.1 p).2
  have hu : u = L u.1 p + (0,z) := by
    ext <;> simp [z,proj.self_of_nhds]
  let h := (ContinuousAlternatingMap.apply ℝ (B × V) ℝ ![(0,v),(0,w)]).comp
    (extDeriv W p).curryLeft
  have hh : h (L u.1 p) = 0 := (lifted_cartan p W A (L u.1) u.1 dw da (dl _) res
    (orth.mono fun _ hy => hy _) (proj.mono fun _ hy => hy _) v w).trans (rate _ v w)
  have hv : h (0,z) = 0 := vertical_cartan p W A dw da res closed z v w
  change h u = 0
  rw [hu, map_add, hh, hv, add_zero]

end NonlinearBKNMorphism.Coupling
