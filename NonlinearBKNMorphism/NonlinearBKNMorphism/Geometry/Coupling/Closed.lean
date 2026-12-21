import NonlinearBKNMorphism.Geometry.Coupling.Minimal

/-!
# Closedness of the correction

In a bundle chart the curvature on commuting coordinate fields is a
bracket. The Jacobi identity gives Bianchi's identity. Parallel transport
of the comoment converts this to the closedness of ζ.
-/

noncomputable section
namespace NonlinearBKNMorphism.Coupling

open VectorField Set
open scoped ContDiff

variable {T B : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Bianchi's identity on commuting coordinate directions. -/
theorem bianchi {X Y Z : T → T} (hX : ContDiff ℝ (minSmoothness ℝ 2) X)
    (hY : ContDiff ℝ (minSmoothness ℝ 2) Y) (hZ : ContDiff ℝ (minSmoothness ℝ 2) Z) :
    lieBracket ℝ X (lieBracket ℝ Y Z) - lieBracket ℝ Y (lieBracket ℝ X Z) +
      lieBracket ℝ Z (lieBracket ℝ X Y) = 0 := by
  funext x
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  have h := leibniz_identity_lieBracket (x := x) le_rfl hX.contDiffAt hY.contDiffAt hZ.contDiffAt
  rw [h, lieBracket_swap (V := lieBracket ℝ X Y) (W := Z)]
  abel

/-- The bracket terms of Cartan's formula for a horizontal triple vanish
because the curvature is vertical. -/
theorem horizontal_closed {π : T →L[ℝ] B} {W : T → TwoForm T}
    {X Y Z : T → T}
    (p : HorizontalPair π W X Y univ) (q : HorizontalPair π W Y Z univ)
    (r : HorizontalPair π W X Z univ) (x : T) :
    fderiv ℝ (pairing W Y Z) x (X x) - fderiv ℝ (pairing W X Z) x (Y x) +
      fderiv ℝ (pairing W X Y) x (Z x) = 0 := by
  have h1 : W x ![lieBracket ℝ X Y x,Z x] = 0 := by
    rw [swap_two, q.orthK x trivial _ (p.curvature_vertical trivial), neg_zero]
  have h2 : W x ![lieBracket ℝ X Z x,Y x] = 0 := by
    rw [swap_two, p.orthK x trivial _ (r.curvature_vertical trivial), neg_zero]
  have h3 : W x ![lieBracket ℝ Y Z x,X x] = 0 := by
    rw [swap_two, p.orthH x trivial _ (q.curvature_vertical trivial), neg_zero]
  have hw := differentiableOn_univ.mp p.smoothW x
  have hx := differentiableOn_univ.mp p.smoothH x
  have hy := differentiableOn_univ.mp p.smoothK x
  have hz := differentiableOn_univ.mp q.smoothK x
  have h := cartan_two hw hx hy hz
  rw [p.closed x trivial, h1, h2, h3, sub_zero, add_zero, sub_zero] at h
  exact h.symm

/-- Exterior derivative of a two-form on constant vector fields. -/
theorem extDeriv_constant_triple {ζ : B → TwoForm B}
    (b : B) (hζ : DifferentiableAt ℝ ζ b) (u v w : B) :
    extDeriv ζ b ![u,v,w] =
      fderiv ℝ (fun z => ζ z ![v,w]) b u - fderiv ℝ (fun z => ζ z ![u,w]) b v +
      fderiv ℝ (fun z => ζ z ![u,v]) b w := by
  have c (a d : B) : lieBracket ℝ (fun _ => a) (fun _ => d) b = 0 := by
    rw [lieBracket, fderiv_fun_const, fderiv_fun_const]
    exact sub_self _
  have zero (a : B) : ζ b ![0,a] = 0 := (ζ b).map_coord_zero 0 rfl
  have h := cartan_two hζ (differentiableAt_const u)
    (differentiableAt_const v) (differentiableAt_const w)
  rw [c, c, c, zero, zero, zero, sub_zero, add_zero, sub_zero] at h
  exact h

/-- Parallelism needs to be tested only on the three curvature terms. -/
theorem correction_closed (π : T →L[ℝ] B) (surj : Function.Surjective π)
    (W : T → TwoForm T) (H : B → T → T)
    (P : ∀ u v, HorizontalPair π W (H u) (H v) univ)
    (lift : ∀ u x, π (H u x) = u)
    (smooth : ∀ u, ContDiff ℝ (minSmoothness ℝ 2) (H u))
    (μ : (T → T) →ₗ[ℝ] (T → ℝ))
    (hm : ∀ u v, Differentiable ℝ (μ (lieBracket ℝ (H u) (H v))))
    (parallel : ∀ x u v w,
      fderiv ℝ (μ (lieBracket ℝ (H v) (H w))) x (H u x) =
        μ (lieBracket ℝ (H u) (lieBracket ℝ (H v) (H w))) x)
    (ζ : B → TwoForm B) (hζ : Differentiable ℝ ζ)
    (coupling : ∀ x u v, ζ (π x) ![u,v] =
      pairing W (H u) (H v) x + μ (lieBracket ℝ (H u) (H v)) x)
    (b : B) : extDeriv ζ b = 0 := by
  obtain ⟨x,rfl⟩ := surj b
  have d (u v w : B) : fderiv ℝ (fun z => ζ z ![v,w]) (π x) u =
      fderiv ℝ (pairing W (H v) (H w)) x (H u x) +
      μ (lieBracket ℝ (H u) (lieBracket ℝ (H v) (H w))) x := by
    have e : ((fun z => ζ z ![v,w]) ∘ π) =
        pairing W (H v) (H w) + μ (lieBracket ℝ (H v) (H w)) := funext fun y => coupling y v w
    have diff : DifferentiableAt ℝ (fun z => ζ z ![v,w]) (π x) :=
      pairing_differentiable (hζ _) (differentiableAt_const v) (differentiableAt_const w)
    have h := congrArg (fun f => fderiv ℝ f x (H u x)) e
    rw [fderiv_comp x diff π.differentiableAt, π.fderiv, ContinuousLinearMap.comp_apply,
      lift, fderiv_add ((P v w).diff trivial) (hm v w x), add_apply, parallel] at h
    exact h
  have cyc (u v w : B) := congrArg (fun Z => μ Z x) (bianchi (smooth u) (smooth v) (smooth w))
  apply ContinuousAlternatingMap.ext
  intro z
  let u := z 0
  let v := z 1
  let w := z 2
  have e : z = ![u,v,w] := by funext i; fin_cases i <;> rfl
  change extDeriv ζ (π x) z = 0
  rw [e, extDeriv_constant_triple _ (hζ _) u v w, d, d, d]
  have h := cyc u v w
  simp only [map_add, map_sub, Pi.add_apply, Pi.sub_apply, map_zero, Pi.zero_apply] at h
  have q := horizontal_closed (P u v) (P v w) (P u w) x
  calc
    _ = (fderiv ℝ (pairing W (H v) (H w)) x (H u x) -
        fderiv ℝ (pairing W (H u) (H w)) x (H v x) +
        fderiv ℝ (pairing W (H u) (H v)) x (H w x)) +
        (μ (lieBracket ℝ (H u) (lieBracket ℝ (H v) (H w))) x -
        μ (lieBracket ℝ (H v) (lieBracket ℝ (H u) (H w))) x +
        μ (lieBracket ℝ (H w) (lieBracket ℝ (H u) (H v))) x) := by ring
    _ = 0 := by rw [q, h, add_zero]

/-- Existence and uniqueness of the descended two-form on a split
projection. The two smooth forms A and M record the horizontal block
and the curvature comoment in base directions before descent. -/
theorem correction_form (π : T →L[ℝ] B) (σ : B →L[ℝ] T) (split : ∀ b, π (σ b) = b)
    (W : T → TwoForm T) (H : B → T → T)
    (P : ∀ u v, HorizontalPair π W (H u) (H v) univ)
    (μ : (T → T) →ₗ[ℝ] (T → ℝ))
    (ham : ∀ u v x w, π w = 0 →
      fderiv ℝ (μ (lieBracket ℝ (H u) (H v))) x w =
        - W x ![lieBracket ℝ (H u) (H v) x, w])
    (A M : T → TwoForm B)
    (ha : ∀ x u v, A x ![u,v] = pairing W (H u) (H v) x)
    (hm : ∀ x u v, M x ![u,v] = μ (lieBracket ℝ (H u) (H v)) x)
    (sa : ContDiff ℝ ∞ A) (sm : ContDiff ℝ ∞ M) :
    ∃! ζ : B → TwoForm B, ContDiff ℝ ∞ ζ ∧ ∀ x u v, ζ (π x) ![u,v] =
      pairing W (H u) (H v) x + μ (lieBracket ℝ (H u) (H v)) x := by
  let ζ := (A + M) ∘ σ
  have hs : ContDiff ℝ ∞ ζ := (sa.add sm).comp σ.contDiff
  have diff (u v : B) : Differentiable ℝ (μ (lieBracket ℝ (H u) (H v))) := by
    have e : μ (lieBracket ℝ (H u) (H v)) = fun z => M z ![u,v] :=
      funext fun z => (hm z u v).symm
    rw [e]
    exact fun z => (sm.differentiable (by simp) z).continuousAlternatingMap_apply
      (g := fun i _ => ![u,v] i) (fun i => differentiableAt_const _)
  have h (x : T) (u v : B) : ζ (π x) ![u,v] =
      pairing W (H u) (H v) x + μ (lieBracket ℝ (H u) (H v)) x := by
    let i : ℝ → T := fun r => r • (x - σ (π x)) + σ (π x)
    have hi : Differentiable ℝ i := (differentiable_id.smul
      (differentiable_const (x - σ (π x)))).add (differentiable_const _)
    have proj (r : ℝ) (_ : r ∈ univ) : π (i r) = π x := by
      simp [i, split]
    obtain ⟨Z, hZ, _⟩ := (P u v).correction isOpen_univ isConnected_univ
      hi.differentiableOn (mapsTo_univ _ _) proj (diff u v).differentiableOn
      (fun z _ => ham u v z)
    have h₀ := hZ 0 trivial
    have h₁ := hZ 1 trivial
    simp only [i, zero_smul, zero_add, one_smul, sub_add_cancel] at h₀ h₁
    change (A (σ (π x)) + M (σ (π x))) ![u,v] = _
    rw [ContinuousAlternatingMap.add_apply, ha, hm, h₀, h₁]
    ring
  refine ⟨ζ, ⟨hs,h⟩, ?_⟩
  rintro η ⟨_,hη⟩
  funext b
  apply ContinuousAlternatingMap.ext
  intro z
  have e : z = ![z 0,z 1] := by funext i; fin_cases i <;> rfl
  have eq := (hη (σ b) (z 0) (z 1)).trans (h (σ b) (z 0) (z 1)).symm
  rwa [split, ← e] at eq

end NonlinearBKNMorphism.Coupling
