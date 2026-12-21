import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Li–Sheng, arXiv 2602.13838v3, Proposition 5.23(i).

The matrix presentations of Definition 5.20 use polynomial equations in
matrix and inverse matrix entries. We prove the affine projection argument
in those coordinates. The scheme version of AlgebraicImageOfSubgroupClosure
uses closed points of schemes instead.

Two sets whose first projections satisfy the same polynomial equations
have intersecting projections of their affine closures, provided one set
is nonempty. The Nullstellensatz reduces this assertion to ruling out a
polynomial separating two cylinders. Finite-dimensional elimination rules
out such a separator.
-/

noncomputable section

namespace ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

open scoped BigOperators

variable {I K X Y : Type}

def IsPoly (a : X → I → ℂ) (f : X → ℂ) : Prop :=
  ∃ p : MvPolynomial I ℂ, ∀ x, MvPolynomial.eval (a x) p = f x

def PolyMap (a : X → I → ℂ) (b : Y → K → ℂ) (f : X → Y) : Prop :=
  ∀ j, IsPoly a (fun x => b (f x) j)

def Solves (a : X → I → ℂ) (D : Set X) (v : I → ℂ) : Prop :=
  ∀ p : MvPolynomial I ℂ,
    (∀ x ∈ D, MvPolynomial.eval (a x) p = 0) → MvPolynomial.eval v p = 0

def zar (a : X → I → ℂ) (D : Set X) : Set X :=
  {x | Solves a D (a x)}

/-- The given coordinates have algebraically closed image in affine space. -/
def Realized (a : X → I → ℂ) : Prop :=
  ∀ v, Solves a Set.univ v → ∃ x, a x = v

def pairCoords (a : X → I → ℂ) (b : Y → K → ℂ) (p : X × Y) :
    (I ⊕ K) → ℂ := Sum.elim (a p.1) (b p.2)

theorem poly_var (a : X → I → ℂ) (i : I) : IsPoly a (fun x => a x i) := by
  refine ⟨MvPolynomial.X i, ?_⟩
  intro x
  simp only [MvPolynomial.eval_X]

theorem poly_const (a : X → I → ℂ) (c : ℂ) : IsPoly a (fun _ => c) := by
  refine ⟨MvPolynomial.C c, ?_⟩
  intro x
  simp only [MvPolynomial.eval_C]

variable {a : X → I → ℂ} {b : Y → K → ℂ}

theorem IsPoly.add {f g : X → ℂ} (hf : IsPoly a f) (hg : IsPoly a g) :
    IsPoly a (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p + q, fun x => by rw [map_add, hp x, hq x]⟩

theorem IsPoly.sub {f g : X → ℂ} (hf : IsPoly a f) (hg : IsPoly a g) :
    IsPoly a (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p - q, fun x => by rw [map_sub, hp x, hq x]⟩

theorem IsPoly.mul {f g : X → ℂ} (hf : IsPoly a f) (hg : IsPoly a g) :
    IsPoly a (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p * q, fun x => by rw [map_mul, hp x, hq x]⟩

theorem poly_sum {ι : Type} [Fintype ι] (f : ι → X → ℂ)
    (hf : ∀ i, IsPoly a (f i)) : IsPoly a (fun x => ∑ i, f i x) := by
  let p : ι → MvPolynomial I ℂ := fun i => Classical.choose (hf i)
  refine ⟨∑ i, p i, ?_⟩
  intro x
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => Classical.choose_spec (hf i) x)

theorem poly_eval {d : X → K → ℂ}
    (hd : ∀ j, IsPoly a (fun x => d x j)) (p : MvPolynomial K ℂ) :
    IsPoly a (fun x => MvPolynomial.eval (d x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using poly_const a c
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hd i)

theorem IsPoly.comp {g : Y → ℂ} {f : X → Y} (hg : IsPoly b g)
    (hf : PolyMap a b f) : IsPoly a (fun x => g (f x)) := by
  obtain ⟨p,hp⟩ := hg
  obtain ⟨q,hq⟩ := poly_eval (a := a) (d := fun x => b (f x)) hf p
  exact ⟨q, fun x => (hq x).trans (hp (f x))⟩

theorem subset_zar (a : X → I → ℂ) (D : Set X) : D ⊆ zar a D :=
  fun x hx _ hp => hp x hx

theorem IsPoly.zero_on {f : X → ℂ} (hf : IsPoly a f) {D : Set X}
    (h : ∀ x ∈ D, f x = 0) {x : X} (hx : x ∈ zar a D) : f x = 0 := by
  obtain ⟨p,hp⟩ := hf
  rw [← hp x]
  exact hx p (fun y hy => (hp y).trans (h y hy))

theorem PolyMap.maps_zar {f : X → Y} (hf : PolyMap a b f)
    {D : Set X} {E : Set Y} (h : ∀ x ∈ D, f x ∈ zar b E)
    {x : X} (hx : x ∈ zar a D) : f x ∈ zar b E := by
  intro p hp
  exact (poly_eval (a := a) (d := fun y => b (f y)) hf p).zero_on
    (D := D) (fun y hy => h y hy p hp) hx

private theorem Solves.reindex {D : Set X} {E : Set Y} {v : I → ℂ}
    (hv : Solves a D v) (j : K → I)
    (h : ∀ x ∈ D, ∃ y ∈ E, a x ∘ j = b y) : Solves b E (v ∘ j) := by
  intro p hp
  have hc : IsPoly (id : (I → ℂ) → I → ℂ)
      (fun u => MvPolynomial.eval (u ∘ j) p) :=
    poly_eval (a := id) (d := fun u : I → ℂ => u ∘ j)
      (fun k => poly_var (id : (I → ℂ) → I → ℂ) (j k)) p
  obtain ⟨q,hq⟩ := hc
  have he (u : I → ℂ) : MvPolynomial.eval u q = MvPolynomial.eval (u ∘ j) p := hq u
  rw [← he v]
  refine hv q ?_
  intro x hx
  obtain ⟨y,hy,heq⟩ := h x hx
  rw [he, heq]
  exact hp y hy

private theorem Solves.realize {D : Set X} {v : I → ℂ}
    (hv : Solves a D v) (ha : Realized a) : ∃ x ∈ zar a D, a x = v := by
  obtain ⟨x,hx⟩ := ha v (fun p hp => hv p (fun y _ => hp y (Set.mem_univ y)))
  refine ⟨x, ?_, hx⟩
  change Solves a D (a x)
  rw [hx]
  exact hv

theorem Realized.pair (ha : Realized a) (hb : Realized b) :
    Realized (pairCoords a b) := by
  intro v hv
  obtain ⟨x,hx⟩ := ha (v ∘ Sum.inl)
    (hv.reindex Sum.inl (fun p _ => ⟨p.1, Set.mem_univ _, rfl⟩))
  obtain ⟨y,hy⟩ := hb (v ∘ Sum.inr)
    (hv.reindex Sum.inr (fun p _ => ⟨p.2, Set.mem_univ _, rfl⟩))
  refine ⟨(x,y), ?_⟩
  funext i
  cases i with
  | inl i => exact congrFun hx i
  | inr j => exact congrFun hy j

def SameEquations (a : X → I → ℂ) (D E : Set X) : Prop :=
  ∀ f : X → ℂ, IsPoly a f → ((∀ x ∈ D, f x = 0) ↔ ∀ x ∈ E, f x = 0)

private theorem same_on_open {D E : Set X} (hs : SameEquations a D E)
    {q : X → ℂ} (hq : IsPoly a q) :
    SameEquations a {x | x ∈ D ∧ q x ≠ 0} {x | x ∈ E ∧ q x ≠ 0} := by
  intro f hf
  have cut (S : Set X) : (∀ x ∈ {x | x ∈ S ∧ q x ≠ 0}, f x = 0) ↔
      ∀ x ∈ S, f x * q x = 0 := by
    constructor
    · intro h x hx
      by_cases he : q x = 0
      · exact mul_eq_zero.mpr (Or.inr he)
      · exact mul_eq_zero.mpr (Or.inl (h x ⟨hx,he⟩))
    · intro h x hx
      exact (mul_eq_zero.mp (h x hx.1)).resolve_right hx.2
  exact (cut D).trans ((hs _ (hf.mul hq)).trans (cut E).symm)

/-- Eliminate one nonzero linear functional at a time. Restricting to its
nonvanishing locus preserves equality of the polynomial equations. -/
private theorem no_separator {Z : Type} (a : X → I → ℂ) (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V < n →
      ∀ (D E : Set X), D.Nonempty → SameEquations a D E →
      ∀ (u : X → Y → V) (l : Z → V →ₗ[ℂ] ℂ) (w : X → Y → ℂ),
      (∀ y z, IsPoly a (fun x => l z (u x y))) →
      (∀ y, IsPoly a (fun x => w x y)) →
      (∀ x ∈ D, ∃ y, (∀ z, l z (u x y) = 0) ∧ w x y ≠ 0) →
      (∀ x ∈ E, ∃ z, ∀ y, l z (u x y) = w x y) → False := by
  classical
  induction n with
  | zero =>
    intro V _ _ _ hd
    exact False.elim (Nat.not_lt_zero _ hd)
  | succ n ih =>
    intro V _ _ _ hd D E hne hs u l w hf hw hD hE
    have pivot : ∃ x ∈ D, ∃ y : Y, ∃ z : Z, l z (u x y) ≠ 0 := by
      by_contra hn
      have hz (y : Y) (z : Z) : ∀ x ∈ E, l z (u x y) = 0 := by
        refine (hs _ (hf y z)).mp ?_
        intro x hx
        by_contra hp
        exact hn ⟨x,hx,y,z,hp⟩
      obtain ⟨x,hx⟩ := hne
      obtain ⟨y,_,hy⟩ := hD x hx
      apply hy
      refine (hs _ (hw y)).mpr ?_ x hx
      intro t ht
      obtain ⟨z,hz'⟩ := hE t ht
      exact (hz' y).symm.trans (hz y z t ht)
    obtain ⟨x₀,hx₀,y₀,z₀,hp⟩ := pivot
    let K₀ := LinearMap.ker (l z₀)
    have hk : K₀ < ⊤ := by
      apply lt_top_iff_ne_top.mpr
      intro e
      have hu : u x₀ y₀ ∈ K₀ := by simp [e]
      exact hp (LinearMap.mem_ker.mp hu)
    have hlt : Module.finrank ℂ K₀ < Module.finrank ℂ V := by
      refine lt_of_le_of_ne K₀.finrank_le ?_
      intro he
      apply hk.ne
      apply Submodule.eq_top_of_finrank_eq
      exact he
    have hd' : Module.finrank ℂ K₀ < n :=
      lt_of_lt_of_le hlt (Nat.le_of_lt_succ hd)
    let q : X → ℂ := fun x => l z₀ (u x y₀)
    let r : X → Y → ℂ := fun x y => l z₀ (u x y)
    let v : X → Y → V := fun x y => q x • u x y - r x y • u x y₀
    have hv (x : X) (y : Y) (z : Z) :
        l z (v x y) = q x * l z (u x y) - r x y * l z (u x y₀) := by
      simp only [v, map_sub, map_smul, smul_eq_mul]
    have hm (x : X) (y : Y) : v x y ∈ K₀ := by
      change l z₀ (v x y) = 0
      rw [hv]
      exact sub_eq_zero.mpr (mul_comm _ _)
    let u' : X → Y → K₀ := fun x y => ⟨v x y,hm x y⟩
    let l' : Z → K₀ →ₗ[ℂ] ℂ := fun z => (l z).comp K₀.subtype
    let w' : X → Y → ℂ := fun x y => q x * w x y - r x y * w x y₀
    have he (x : X) (y : Y) (z : Z) :
        l' z (u' x y) = q x * l z (u x y) - r x y * l z (u x y₀) := hv x y z
    refine ih K₀ hd' {x | x ∈ D ∧ q x ≠ 0} {x | x ∈ E ∧ q x ≠ 0}
      ⟨x₀,hx₀,hp⟩ (same_on_open hs (hf y₀ z₀)) u' l' w' ?_ ?_ ?_ ?_
    · intro y z
      simp only [he]
      exact ((hf y₀ z₀).mul (hf y z)).sub ((hf y z₀).mul (hf y₀ z))
    · intro y
      exact ((hf y₀ z₀).mul (hw y)).sub ((hf y z₀).mul (hw y₀))
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := hD x hx.1
      have hr : r x y = 0 := hy z₀
      refine ⟨y, ?_, ?_⟩
      · intro z
        rw [he, hr, hy z, mul_zero, zero_mul, sub_zero]
      · change q x * w x y - r x y * w x y₀ ≠ 0
        rw [hr, zero_mul, sub_zero]
        exact mul_ne_zero hx.2 hy'
    · intro x hx
      obtain ⟨z,hz⟩ := hE x hx.1
      refine ⟨z, ?_⟩
      intro y
      change l' z (u' x y) = q x * w x y - r x y * w x y₀
      rw [he, hz y, hz y₀]

private def FiniteSlices {Z : Type} (P : X → Y → Z → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u : X → Y → ι → ℂ)
    (l : Z → (ι → ℂ) →ₗ[ℂ] ℂ), ∀ x y z, l z (u x y) = P x y z

private def restrictLinear {ι κ : Type} (j : ι → κ) :
    (κ → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun f := f ∘ j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def evalUnit : (Unit → ℂ) →ₗ[ℂ] ℂ where
  toFun f := f ()
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def triple (v : I → ℂ) (y z : K → ℂ) : (I ⊕ (K ⊕ K)) → ℂ :=
  Sum.elim v (Sum.elim y z)

private theorem finite_slices (a : X → I → ℂ) (p : MvPolynomial (I ⊕ (K ⊕ K)) ℂ) :
    FiniteSlices (fun x (y z : K → ℂ) => MvPolynomial.eval (triple (a x) y z) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨Unit, inferInstance, fun _ _ _ => c, fun _ => evalUnit, ?_⟩
    intro x y z
    change c = MvPolynomial.eval (triple (a x) y z) (MvPolynomial.C c)
    rw [MvPolynomial.eval_C]
  | add p q hp hq =>
    obtain ⟨ι,fi,u,l,hu⟩ := hp
    obtain ⟨κ,fk,v,m,hv⟩ := hq
    letI : Fintype ι := fi
    letI : Fintype κ := fk
    refine ⟨ι ⊕ κ, inferInstance, fun x y => Sum.elim (u x y) (v x y),
      fun z => (l z).comp (restrictLinear (Sum.inl : ι → ι ⊕ κ)) +
        (m z).comp (restrictLinear (Sum.inr : κ → ι ⊕ κ)), ?_⟩
    intro x y z
    change l z (u x y) + m z (v x y) = _
    simp only [hu, hv, map_add]
  | mul_X p i hp =>
    obtain ⟨ι,fi,u,l,hu⟩ := hp
    rcases i with i | (i | i)
    · refine ⟨ι,fi,fun x y => a x i • u x y,l,?_⟩
      intro x y z
      simp only [map_smul, smul_eq_mul, hu, map_mul, MvPolynomial.eval_X]
      exact mul_comm _ _
    · refine ⟨ι,fi,fun x y => y i • u x y,l,?_⟩
      intro x y z
      simp only [map_smul, smul_eq_mul, hu, map_mul, MvPolynomial.eval_X]
      exact mul_comm _ _
    · refine ⟨ι,fi,u,fun z => z i • l z,?_⟩
      intro x y z
      simp only [map_mul, MvPolynomial.eval_X]
      change z i * l z (u x y) = MvPolynomial.eval (triple (a x) y z) p * z i
      rw [hu, mul_comm]

private theorem triple_poly (a : X → I → ℂ) (y z : K → ℂ)
    (p : MvPolynomial (I ⊕ (K ⊕ K)) ℂ) :
    IsPoly a (fun x => MvPolynomial.eval (triple (a x) y z) p) := by
  refine poly_eval (d := fun x => triple (a x) y z) ?_ p
  rintro (i | j)
  · exact poly_var a i
  · exact poly_const a (Sum.elim y z j)

/-- If the two vanishing ideals are comaximal, writing one as a sum
produces a separating polynomial. Otherwise a maximal ideal containing
both gives a common complex point by the weak Nullstellensatz. -/
private theorem common_zero [Finite I] (S T : Set (I → ℂ))
    (h : ∀ p : MvPolynomial I ℂ, (∀ v ∈ S, MvPolynomial.eval v p = 0) →
      (∀ v ∈ T, MvPolynomial.eval v p = 1) → False) :
    ∃ v, Solves id S v ∧ Solves id T v := by
  let van (W : Set (I → ℂ)) : Ideal (MvPolynomial I ℂ) :=
    { carrier := {p | ∀ v ∈ W, MvPolynomial.eval v p = 0}
      zero_mem' := fun v _ => map_zero _
      add_mem' := by
        intro p q hp hq v hv
        rw [map_add, hp v hv, hq v hv, add_zero]
      smul_mem' := by
        intro p q hq v hv
        change MvPolynomial.eval v (p * q) = 0
        rw [map_mul, hq v hv, mul_zero] }
  have hn : van S ⊔ van T ≠ ⊤ := by
    intro e
    have hone : (1 : MvPolynomial I ℂ) ∈ van S ⊔ van T := by simp [e]
    obtain ⟨p,hp,q,hq,hpq⟩ := Submodule.mem_sup.mp hone
    refine h p hp ?_
    intro v hv
    change ∀ z ∈ T, MvPolynomial.eval z q = 0 at hq
    have he := congrArg (MvPolynomial.eval v) hpq
    rw [map_add, hq v hv, add_zero, map_one] at he
    exact he
  obtain ⟨M,hmax,hM⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨v,hv⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hmax
  have sol (W : Set (I → ℂ)) (hw : van W ≤ M) : Solves id W v := by
    intro p hp
    have hm : p ∈ M := hw (show p ∈ van W from hp)
    rw [hv, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
    exact hm
  exact ⟨v, sol S (le_trans le_sup_left hM), sol T (le_trans le_sup_right hM)⟩

/-- The affine projection intersection lemma used for subgroup images. -/
theorem intersect_projected_closures [Finite I] [Finite K]
    (ha : Realized a) (hb : Realized b) (hi : Function.Injective a)
    (D E : Set (X × Y)) (hne : D.Nonempty)
    (hs : SameEquations a (Prod.fst '' D) (Prod.fst '' E)) :
    ∃ p ∈ zar (pairCoords a b) D, ∃ q ∈ zar (pairCoords a b) E, p.1 = q.1 := by
  classical
  let S : Set ((I ⊕ (K ⊕ K)) → ℂ) :=
    {v | ∃ p ∈ D, ∃ z : K → ℂ, v = triple (a p.1) (b p.2) z}
  let T : Set ((I ⊕ (K ⊕ K)) → ℂ) :=
    {v | ∃ p ∈ E, ∃ y : K → ℂ, v = triple (a p.1) y (b p.2)}
  obtain ⟨p₀,hp₀⟩ := hne
  obtain ⟨v,hv,hw⟩ := common_zero S T (by
    intro P hP hQ
    obtain ⟨ι,fi,u,l,hu⟩ := finite_slices a P
    letI : Fintype ι := fi
    refine no_separator (Y := K → ℂ) (Z := K → ℂ) a
      (Module.finrank ℂ (ι → ℂ) + 1) (ι → ℂ) (Nat.lt_succ_self _)
      (Prod.fst '' D) (Prod.fst '' E) ⟨p₀.1,p₀,hp₀,rfl⟩ hs u l
      (fun _ _ => 1) ?_ ?_ ?_ ?_
    · intro y z
      simp only [hu]
      exact triple_poly a y z P
    · exact fun _ => poly_const a 1
    · rintro _ ⟨p,hp,rfl⟩
      refine ⟨b p.2, ?_, one_ne_zero⟩
      intro z
      exact (hu p.1 (b p.2) z).trans (hP _ ⟨p,hp,z,rfl⟩)
    · rintro _ ⟨p,hp,rfl⟩
      refine ⟨b p.2, ?_⟩
      intro y
      exact (hu p.1 y (b p.2)).trans (hQ _ ⟨p,hp,y,rfl⟩))
  let j : I ⊕ K → I ⊕ (K ⊕ K) := Sum.elim Sum.inl (fun k => Sum.inr (Sum.inl k))
  let k : I ⊕ K → I ⊕ (K ⊕ K) := Sum.elim Sum.inl (fun i => Sum.inr (Sum.inr i))
  have hd : Solves (pairCoords a b) D (v ∘ j) := by
    refine hv.reindex j ?_
    rintro _ ⟨p,hp,z,rfl⟩
    refine ⟨p,hp,?_⟩
    funext i
    cases i <;> rfl
  have he : Solves (pairCoords a b) E (v ∘ k) := by
    refine hw.reindex k ?_
    rintro _ ⟨p,hp,y,rfl⟩
    refine ⟨p,hp,?_⟩
    funext i
    cases i <;> rfl
  obtain ⟨p,hp,ep⟩ := hd.realize (ha.pair hb)
  obtain ⟨q,hq,eq⟩ := he.realize (ha.pair hb)
  refine ⟨p,hp,q,hq,hi ?_⟩
  funext i
  exact (congrFun ep (Sum.inl i)).trans (congrFun eq (Sum.inl i)).symm

end ComplexFiberBundle.Geometry.FlatBundles.AffineCoordinates

end