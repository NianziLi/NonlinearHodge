import ComplexFiberBundle.Geometry.WeilCriterion.WeilCurveFrames
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The direct-sum step of the Weil criterion

Use horizontal coefficients, so the change law in vector bundle frames is
`Aⱼ T = T Aᵢ + dT`. The maps splitting the bundle are holomorphic and
can depend on the base point. Their derivatives enter the induced forms.
-/

noncomputable section

open Filter TopologicalSpace Topology
open scoped Manifold

namespace NonlinearHodge.PaperGeometry.Weil.Remak

local notation "IC" => 𝓘(ℂ, ℂ)
variable {S ι : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {O : ι → Opens S} {J : ι → ι → S → ℂ →L[ℂ] ℂ}


variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Holomorphic transition matrices from frame i to frame j. -/
structure Bundle (O : ι → Opens S) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  T : ι → ι → S → V →L[ℂ] V
  hol (i j : ι) : MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] V) (T i j) (O i ∩ O j)
  refl (i : ι) (s : S) : s ∈ O i → ∀ w, T i i s w = w
  cocycle (i j k : ι) (s : S) : s ∈ O i → s ∈ O j → s ∈ O k →
    ∀ w, T j k s (T i j s w) = T i k s w

/-- Local matrix of a holomorphic bundle morphism. -/
structure Hom (A : Bundle O V) (B : Bundle O W) where
  matrix : ι → S → V →L[ℂ] W
  hol (i : ι) : MDifferentiableOn IC 𝓘(ℂ,V →L[ℂ] W) (matrix i) (O i)
  comm (i j : ι) (s : S) : s ∈ O i → s ∈ O j →
    ∀ w, matrix j s (A.T i j s w) = B.T i j s (matrix i s w)

/-- A vector bundle connection in the horizontal-lift convention. -/
structure Forms (e : CurveFrames O J) (A : Bundle O V) where
  coeff : ι → S → ℂ →L[ℂ] V →L[ℂ] V
  hol (i : ι) : MDifferentiableOn IC 𝓘(ℂ,ℂ →L[ℂ] V →L[ℂ] V) (coeff i) (O i)
  overlap (i j : ι) (s : S) : s ∈ O i → s ∈ O j → ∀ v w,
    coeff j s (J i j s v) (A.T i j s w) =
      A.T i j s (coeff i s v w) + e.D i (A.T i j) s v w

variable {A : Bundle O V} {B : Bundle O W} {e : CurveFrames O J}

/-- Differentiate the commutative square of transition matrices. -/
theorem Hom.differentiated (F : Hom A B) (e : CurveFrames O J)
    (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (v : ℂ) (w : V) :
    F.matrix j s (e.D i (A.T i j) s v w) +
      e.D j (F.matrix j) s (J i j s v) (A.T i j s w) =
      B.T i j s (e.D i (F.matrix i) s v w) + e.D i (B.T i j) s v (F.matrix i s w) := by
  have hU : (O i ∩ O j : Set S) ∈ 𝓝 s :=
    ((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩
  have hm : (fun y => (F.matrix j y).comp (A.T i j y)) =ᶠ[𝓝 s]
      (fun y => (B.T i j y).comp (F.matrix i y)) := by
    filter_upwards [hU] with y hy
    exact ContinuousLinearMap.ext (F.comm i j y hy.1 hy.2)
  have he := hm.mfderiv_eq (I := IC) (I' := 𝓘(ℂ,V →L[ℂ] W))
  have fi := (F.hol i).mdifferentiableAt ((O i).isOpen.mem_nhds hi)
  have fj := (F.hol j).mdifferentiableAt ((O j).isOpen.mem_nhds hj)
  have ha := (A.hol i j).mdifferentiableAt hU
  have hb := (B.hol i j).mdifferentiableAt hU
  rw [e.D_change hi hj fj, ← e.D_comp hi fj ha, ← e.D_comp hi hb fi,
    e.D_eq_mfderiv hi (fj.clm_comp ha), e.D_eq_mfderiv hi (hb.clm_comp fi), he]
  rfl

namespace Forms

/-- The coefficient corresponding to F ∘ ∇ ∘ K. For horizontal coefficients
the derivative of the incoming map K occurs with a minus sign. -/
def sandwich (a : Forms e A) (F : Hom A B) (K : Hom B A) (i : ι) (s : S) :
    ℂ →L[ℂ] W →L[ℂ] W :=
  ((F.matrix i s).postcomp W).comp
    (((K.matrix i s).precomp V).comp (a.coeff i s) - e.D i (K.matrix i) s)

theorem sandwich_apply (a : Forms e A) (F : Hom A B) (K : Hom B A)
    (i : ι) (s : S) (v : ℂ) (w : W) :
    a.sandwich F K i s v w =
      F.matrix i s (a.coeff i s v (K.matrix i s w) - e.D i (K.matrix i) s v w) := rfl

theorem sandwich_hol [FiniteDimensional ℂ W] [FiniteDimensional ℂ V]
    (a : Forms e A) (F : Hom A B) (K : Hom B A) (i : ι) (s : S) (hi : s ∈ O i) :
    MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] W →L[ℂ] W) (a.sandwich F K i) s := by
  have hn := (O i).isOpen.mem_nhds hi
  have ha := (a.hol i).mdifferentiableAt hn
  have hf := (F.hol i).mdifferentiableAt hn
  have hk := (K.hol i).mdifferentiableAt hn
  exact (hf.clm_postcomp (F₁ := W)).clm_comp
    (((hk.clm_precomp (F₃ := V)).clm_comp ha).sub (e.hol_D hi (K.hol i)))

/-- In this formula F and K need not be mutually inverse. Their composite
multiplies the inhomogeneous term. -/
theorem sandwich_overlap (a : Forms e A) (F : Hom A B) (K : Hom B A)
    (i j : ι) (s : S) (hi : s ∈ O i) (hj : s ∈ O j) (v : ℂ) (w : W) :
    a.sandwich F K j s (J i j s v) (B.T i j s w) =
      B.T i j s (a.sandwich F K i s v w) +
        F.matrix j s (K.matrix j s (e.D i (B.T i j) s v w)) := by
  have h := K.differentiated e i j s hi hj v w
  rw [sandwich_apply, sandwich_apply, K.comm i j s hi hj,
    a.overlap i j s hi hj, ← F.comm i j s hi hj, ← map_add]
  apply congrArg (F.matrix j s)
  rw [map_sub]
  exact sub_eq_iff_eq_add.mpr (by rw [add_assoc, h]; abel)

end Forms

variable {I : Type*} [Fintype I] {V' : I → Type*}
  [∀ a, NormedAddCommGroup (V' a)] [∀ a, NormedSpace ℂ (V' a)]
  {factors : ∀ a : I, Bundle O (V' a)}

/-- The splitting identities needed here hold for every holomorphic
direct sum, in particular for a Remak decomposition. -/
structure Decomposition (A : Bundle O V) (factors : ∀ a : I, Bundle O (V' a)) where
  incl : ∀ a, Hom (factors a) A
  proj : ∀ a, Hom A (factors a)
  left (a : I) (i : ι) (s : S) : s ∈ O i →
    ∀ w, (proj a).matrix i s ((incl a).matrix i s w) = w
  total (i : ι) (s : S) : s ∈ O i →
    ∀ w, (∑ a, (incl a).matrix i s ((proj a).matrix i s w)) = w

variable [FiniteDimensional ℂ V] [∀ a, FiniteDimensional ℂ (V' a)]

namespace Decomposition

variable (split : Decomposition A factors)

/-- Project the connection onto one direct summand. -/
def restrict (b : Forms e A) (a : I) : Forms e (factors a) where
  coeff := b.sandwich (split.proj a) (split.incl a)
  hol i s hi := (b.sandwich_hol _ _ i s hi).mdifferentiableWithinAt
  overlap i j s hi hj v w := by
    rw [Forms.sandwich_overlap _ _ _ i j s hi hj, split.left a j s hj]

/-- Sum the connections, allowing the projections to vary holomorphically. -/
def assemble (b : ∀ a, Forms e (factors a)) : Forms e A where
  coeff i s := ∑ a, (b a).sandwich (split.incl a) (split.proj a) i s
  hol i s hi := by
    classical
    have h (t : Finset I) : MDifferentiableAt IC 𝓘(ℂ,ℂ →L[ℂ] V →L[ℂ] V)
        (fun y => ∑ a ∈ t, (b a).sandwich (split.incl a) (split.proj a) i y) s := by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact mdifferentiableAt_const
      | insert a t ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((b a).sandwich_hol _ _ i s hi).add ih
    exact (h Finset.univ).mdifferentiableWithinAt
  overlap i j s hi hj v w := by
    simp only [ContinuousLinearMap.sum_apply, Forms.sandwich_overlap _ _ _ i j s hi hj,
      Finset.sum_add_distrib, map_sum, split.total j s hj]

theorem nonempty_iff (split : Decomposition A factors) :
    Nonempty (Forms e A) ↔ ∀ a, Nonempty (Forms e (factors a)) := by
  constructor
  · rintro ⟨b⟩ a
    exact ⟨split.restrict b a⟩
  · intro h
    exact ⟨split.assemble (fun a => (h a).some)⟩

end Decomposition

variable {G H : Type*} [Group G] [NormedAddCommGroup H] [NormedSpace ℂ H]
  [Module (MonoidAlgebra ℂ G) H]
  {g : ι → ι → S → G} {shift : ι → ι → S → ℂ → H}

/-- Identify the coefficient space with endomorphisms. The linear action
is conjugation by the transition, and the shift is its right logarithmic
derivative. For the adjoint bundle the transition is Ad(g) and the shift
is ad applied to the principal shift. -/
structure EndCoordinates (e : CurveFrames O J) (A : Bundle O V) (g : ι → ι → S → G)
    (shift : ι → ι → S → ℂ → H) where
  coord : H ≃L[ℂ] (V →L[ℂ] V)
  conjugation (i j : ι) (s : S) : s ∈ O i → s ∈ O j → ∀ b w,
    coord (MonoidAlgebra.of ℂ G (g i j s) • b) (A.T i j s w) = A.T i j s (coord b w)
  logarithmic (i j : ι) (s : S) : s ∈ O i → s ∈ O j → ∀ v w,
    coord (shift i j s v) (A.T i j s w) = e.D i (A.T i j) s v w

omit [FiniteDimensional ℂ V] in
theorem EndCoordinates.forms_iff (C : EndCoordinates e A g shift) :
    Nonempty (ConnectionForms O g J shift) ↔ Nonempty (Forms e A) := by
  constructor
  · rintro ⟨b⟩
    refine ⟨⟨fun i s => C.coord.toContinuousLinearMap.comp (b.coeff i s), ?_, ?_⟩⟩
    · intro i s hi
      exact (mdifferentiableWithinAt_const (c := C.coord.toContinuousLinearMap)).clm_comp
        (b.hol i s hi)
    · intro i j s hi hj v w
      change C.coord (b.coeff j s (J i j s v)) (A.T i j s w) =
        A.T i j s (C.coord (b.coeff i s v) w) + _
      rw [b.overlap i j s hi hj, map_add, ContinuousLinearMap.add_apply,
        C.conjugation i j s hi hj, C.logarithmic i j s hi hj]
  · rintro ⟨b⟩
    refine ⟨⟨fun i s => C.coord.symm.toContinuousLinearMap.comp (b.coeff i s), ?_, ?_⟩⟩
    · intro i s hi
      exact (mdifferentiableWithinAt_const (c := C.coord.symm.toContinuousLinearMap)).clm_comp
        (b.hol i s hi)
    · intro i j s hi hj v
      change C.coord.symm (b.coeff j s (J i j s v)) =
        MonoidAlgebra.of ℂ G (g i j s) • C.coord.symm (b.coeff i s v) + shift i j s v
      apply C.coord.injective
      rw [C.coord.apply_symm_apply, map_add]
      apply ContinuousLinearMap.ext
      intro w
      have hw : A.T i j s (A.T j i s w) = w := by
        rw [A.cocycle j i j s hj hi hj, A.refl j s hj]
      rw [← hw, ContinuousLinearMap.add_apply, C.conjugation i j s hi hj,
        C.logarithmic i j s hi hj, C.coord.apply_symm_apply, b.overlap i j s hi hj]

/-- The Remak input of the nonlinear Weil criterion follows from the
classical indecomposable criterion on the individual factors. -/
theorem adjointForms_iff (split : Decomposition A factors)
    (C : EndCoordinates e A g shift) (degree : I → ℤ)
    (weil : ∀ a, Nonempty (Forms e (factors a)) ↔ degree a = 0) :
    Nonempty (ConnectionForms O g J shift) ↔ ∀ a, degree a = 0 :=
  C.forms_iff.trans (split.nonempty_iff.trans (forall_congr' weil))

section Representation

variable {L P : Type*} [TopologicalSpace G] [NormedAddCommGroup L] [NormedSpace ℂ L]
  [ChartedSpace L G] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [Module (MonoidAlgebra ℂ G) P]

local notation "IL" => 𝓘(ℂ,L)
local notation "IE" => 𝓘(ℂ,V →L[ℂ] V)

omit [FiniteDimensional ℂ V] in
/-- Differentiate the representation identity ρ(t(y)t(s)⁻¹)ρ(t(s)) = ρ(t(y)). -/
theorem representation_logarithmic (ρ : G →* (V →L[ℂ] V))
    (hol : MDifferentiableAt IL IE ρ 1)
    {t : S → G} {s : S} (ht : MDifferentiableAt IC IL t s)
    (hr : MDifferentiableAt IL IL (fun h : G => h * (t s)⁻¹) (t s))
    {T : S → V →L[ℂ] V} (eq : T =ᶠ[𝓝 s] ρ ∘ t) (u : ℂ) (w : V) :
    (by exact mfderiv IL IE ρ 1 (mfderiv IL IL (fun h : G => h * (t s)⁻¹) (t s)
      (mfderiv IC IL t s u)) : V →L[ℂ] V) (T s w) = (by exact mfderiv IC IE T s u : V →L[ℂ] V) w := by
  let r (h : G) := h * (t s)⁻¹
  let R : (V →L[ℂ] V) →L[ℂ] V →L[ℂ] V := (T s).precomp V
  have hrt : r (t s) = 1 := mul_inv_cancel _
  have hρ : MDifferentiableAt IL IE ρ (r (t s)) := by rwa [hrt]
  have heq : R ∘ ((ρ ∘ r) ∘ t) =ᶠ[𝓝 s] T := by
    filter_upwards [eq] with y hy
    change (ρ (t y * (t s)⁻¹)) * T s = T y
    rw [eq.eq_of_nhds, hy, Function.comp_apply, Function.comp_apply,
      ← map_mul, inv_mul_cancel_right]
  have hd := heq.mfderiv_eq (I := IC) (I' := IE)
  rw [mfderiv_comp s R.differentiableAt.mdifferentiableAt ((hρ.comp (t s) hr).comp s ht),
    mfderiv_eq_fderiv, R.fderiv, mfderiv_comp s (hρ.comp (t s) hr) ht,
    mfderiv_comp (t s) hρ hr, hrt] at hd
  exact congrArg (fun M : V →L[ℂ] V => M w) (DFunLike.congr_fun hd u)

/-- Construct endomorphism coordinates when the vector bundle is associated
via ρ and the principal shift is the derivative translated to the identity.
For the adjoint bundle take ρ = Ad and ad = dρ at the identity. -/
def EndCoordinates.ofRepresentation (e : CurveFrames O J) (A : Bundle O V)
    (g : ι → ι → S → G) (b : ι → ι → S → ℂ → P)
    (ad : P →ₗ[MonoidAlgebra ℂ G] H) (coord : H ≃L[ℂ] (V →L[ℂ] V))
    (lieFrame : P ≃L[ℂ] L) (ρ : G →* (V →L[ℂ] V))
    (hol : MDifferentiableAt IL IE ρ 1)
    (right : ∀ z : G, MDifferentiableAt IL IL (fun h : G => h * z⁻¹) z)
    (transition : ∀ i j s, s ∈ O i → s ∈ O j → A.T i j s = ρ (g i j s))
    (holG : ∀ i j, MDifferentiableOn IC IL (g i j) (O i ∩ O j))
    (conj : ∀ (z : G) (h : H) (w : V),
      coord (MonoidAlgebra.of ℂ G z • h) (ρ z w) = ρ z (coord h w))
    (dad : ∀ p, coord (ad p) = mfderiv IL IE ρ 1 (lieFrame p))
    (shiftLaw : ∀ i j s, s ∈ O i → s ∈ O j → ∀ v,
      lieFrame (b i j s v) =
        mfderiv IL IL (fun h : G => h * (g i j s)⁻¹) (g i j s)
          (mfderiv IC IL (g i j) s (mfderiv IC IC (e.chart i).symm (e.chart i s) v))) :
    EndCoordinates e A g (fun i j s v => ad (b i j s v)) where
  coord := coord
  conjugation i j s hi hj h w := by
    rw [transition i j s hi hj, conj]
  logarithmic i j s hi hj v w := by
    have hn : (O i ∩ O j : Set S) ∈ 𝓝 s :=
      ((O i).isOpen.inter (O j).isOpen).mem_nhds ⟨hi,hj⟩
    have eq : A.T i j =ᶠ[𝓝 s] ρ ∘ g i j := by
      filter_upwards [hn] with y hy
      exact transition i j y hy.1 hy.2
    rw [dad, shiftLaw i j s hi hj, e.D_eq_mfderiv hi ((A.hol i j).mdifferentiableAt hn)]
    exact representation_logarithmic ρ hol ((holG i j).mdifferentiableAt hn) (right _) eq _ _

end Representation

end NonlinearHodge.PaperGeometry.Weil.Remak
