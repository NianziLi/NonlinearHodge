import NonlinearBKNMorphism.Examples.EllipticSections.WeierstrassModel

/-!
# Regular matrix representations on the elliptic cubic

A regular function is given on a principal open neighborhood of each
point by a quotient of homogeneous polynomials of the same degree.
We prove that such functions pull back to entire periodic functions.
Consequently regular matrices cannot separate points of the cubic.
-/

noncomputable section
namespace NonlinearBKNMorphism.Examples.EllipticSections.Weierstrass
open Subexamples.Conic.Elliptic Complex Filter Topology Set MvPolynomial

variable {M : PeriodPair}

def Regular (f : Curve M → ℂ) : Prop :=
  ∀ p : Curve M, ∃ (d : ℕ) (P Q : MvPolynomial (Fin 3) ℂ), P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧
    ¬ Vanishes Q p.val ∧
    ∀ (q : Curve M) (v : Fin 3 → ℂ) (hv : v ≠ 0),
      Projectivization.mk ℂ v hv = q.val → aeval v Q ≠ 0 → f q = aeval v P / aeval v Q

theorem Regular.analytic {f : Curve M → ℂ} (hf : Regular f) (z : ℂ) :
    AnalyticAt ℂ (fun t ↦ f (uniformization M (projection M t))) z := by
  let e := fun t ↦ uniformization M (projection M t)
  obtain ⟨d,P,Q,_,hq,hn,h⟩ := hf (e z)
  obtain ⟨u,hu,he⟩ := holomorphic M z
  have hu' : ∀ᶠ t in 𝓝 z, ∃ h : u t ≠ 0, Projectivization.mk ℂ (u t) h = (e t).val := he
  obtain ⟨hz,hz'⟩ := hu'.self_of_nhds
  have hnz : aeval (u z) Q ≠ 0 := by
    intro h0
    apply hn
    rw [← hz']
    exact (vanishes_iff hq hz).mpr h0
  have hp := AnalyticAt.aeval_mvPolynomial hu P
  have hq' := AnalyticAt.aeval_mvPolynomial hu Q
  apply (hp.div hq' hnz).congr
  filter_upwards [hu',hq'.continuousAt.eventually_ne hnz] with t ht ht'
  obtain ⟨ht,ht''⟩ := ht
  exact (h (e t) (u t) ht ht'' ht').symm

theorem Regular.constant {f : Curve M → ℂ} (hf : Regular f) (p q : Curve M) : f p = f q := by
  let g := fun t ↦ f (uniformization M (projection M t))
  have hd : Differentiable ℂ g := fun t ↦ (hf.analytic t).differentiableAt
  have hper (s t : ℂ) (ht : t ∈ M.lattice) : g (s+t) = g s := by
    have hz : projection M t = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
    simp only [g,map_add,hz,add_zero]
  obtain ⟨u,rfl⟩ := (uniformization M).surjective p
  obtain ⟨v,rfl⟩ := (uniformization M).surjective q
  obtain ⟨s,rfl⟩ := (covering M).surjective u
  obtain ⟨t,rfl⟩ := (covering M).surjective v
  exact hd.apply_eq_apply_of_bounded
    (IsZLattice.isCompact_range_of_periodic M.lattice g hd.continuous hper).isBounded s t

theorem no_regular_matrix {ι κ : Type*} (A : Curve M → Matrix ι κ ℂ)
    (hA : ∀ i j, Regular (fun p ↦ A p i j)) (p q : Curve M) : A p = A q :=
  Matrix.ext fun i j ↦ (hA i j).constant p q

theorem non_linear_closure {a : Base M} (ha : ¬ IsOfFinAddOrder a) :
    projectiveClosure (range (model M ∘ Translations.period a)) =
      {p | Vanishes (equation M) p} ∧
    ∀ n (A : Curve M → Matrix (Fin n) (Fin n) ℂ),
      (∀ i j, Regular (fun p ↦ A p i j)) → ¬ Function.Injective A := by
  refine ⟨closure_is_cubic ha,?_⟩
  intro n A hA hi
  have he := no_regular_matrix A hA (uniformization M a) (uniformization M 0)
  have hz := (uniformization M).injective (hi he)
  apply ha
  rw [hz,isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨1,by decide,by simp⟩

end NonlinearBKNMorphism.Examples.EllipticSections.Weierstrass
