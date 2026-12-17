import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.GroupTheory.OrderOfElement

/-
Li–Sheng, arXiv:2602.13838v3, the definition preceding Lemma 2.35
and the Cartan decomposition argument in Proposition 5.28, near line 2219.

We use the finite central quotient description of complex reductivity.
The quotient atlas is expressed by local holomorphic inverses in the
ordinary open coordinates of the complex torus. Semisimplicity is the
vanishing of the solvable radical, with the bracket obtained by
differentiating the adjoint action.

Raising the torus coordinates to the order of the finite kernel gives
characters on the quotient. Their differentials separate the central
tangent directions by the local quotient chart and semisimplicity of
the second factor. Compactness forces both character returns to have
unit modulus, which kills the real and imaginary parts of the velocity.
-/

noncomputable section

open Filter
open scoped Manifold ContDiff Topology

namespace NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

universe u

abbrev Vec (r : ℕ) := Fin r → ℂ
abbrev Torus (r : ℕ) := Fin r → ℂˣ

/-- Manifold differential in the model coordinates of the tangent fibers. -/
def chartD (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    (f : M → N) (x : M) : E →L[ℂ] F :=
  mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x

private lemma chartD_compAt
    {E F B : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {P : Type*} [TopologicalSpace P] [ChartedSpace B P]
    {f : M → N} {g : N → P} (x : M)
    (hg : MDifferentiableAt 𝓘(ℂ,F) 𝓘(ℂ,B) g (f x))
    (hf : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) f x) (v : E) :
    chartD E B (g ∘ f) x v =
      chartD F B g (f x) (chartD E F f x v) := by
  unfold chartD
  rw [mfderiv_comp x hg hf]
  rfl

private lemma chartD_congr
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    {N : Type*} [TopologicalSpace N] [ChartedSpace F N]
    {f g : M → N} {x : M} (h : f =ᶠ[𝓝 x] g) (v : E) :
    chartD E F f x v = chartD E F g x v := by
  have he : chartD E F f x = chartD E F g x := by
    unfold chartD
    apply Filter.EventuallyEq.mfderiv_eq
    exact h
  rw [he]

private lemma chartD_id
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (x : M) (v : E) :
    chartD E E (id : M → M) x v = v := by
  unfold chartD
  rw [mfderiv_id]
  rfl

/-- Evaluation of an additive-to-multiplicative one-parameter subgroup. -/
def evalLine {G : Type*} [Group G] (c : ℂ →+ Additive G) (z : ℂ) : G :=
  (c z).toMul

private lemma evalLine_zero {G : Type*} [Group G]
    (c : ℂ →+ Additive G) : evalLine c 0 = 1 :=
  congrArg (fun x : Additive G => x.toMul) (map_zero c)

private lemma evalLine_add {G : Type*} [Group G]
    (c : ℂ →+ Additive G) (z w : ℂ) :
    evalLine c (z + w) = evalLine c z * evalLine c w :=
  congrArg (fun x : Additive G => x.toMul) (map_add c z w)

def conjBy {G : Type*} [Group G] (g x : G) : G := g * x * g⁻¹

private lemma conjBy_one {G : Type*} [Group G] (g : G) :
    conjBy g 1 = 1 := by
  unfold conjBy
  rw [mul_one, mul_inv_cancel]

/-- Maximality among compact subgroups under inclusion. -/
def IsMaximalCompact {G : Type*} [Group G] [TopologicalSpace G]
    (L : Subgroup G) : Prop :=
  IsCompact (L : Set G) ∧ ∀ K : Subgroup G,
    IsCompact (K : Set G) → L ≤ K → K ≤ L

section LieDefinitions

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace E G]

/-- A holomorphic one-parameter subgroup with specified initial velocity. -/
def Generates (Z : E) (c : ℂ →+ Additive G) : Prop :=
  MDifferentiable 𝓘(ℂ,ℂ) 𝓘(ℂ,E) (evalLine c) ∧
  chartD ℂ E (evalLine c) 0 1 = Z

/-- The graph of the exponential given by evaluation at time one. -/
def ExpGraph (Z : E) (g : G) : Prop :=
  ∃ c : ℂ →+ Additive G, Generates E G Z c ∧ evalLine c 1 = g

/-- The real Lie algebra of a subgroup in real-time exponential form. -/
def subgroupLie (L : Subgroup G) : Set E :=
  {Z | ∃ c : ℂ →+ Additive G, Generates E G Z c ∧
    ∀ t : ℝ, evalLine c (t : ℂ) ∈ L}

/-- For connected G, centrality is bi-invariance of the invariant
vector field with the given value at the identity. -/
def centralLie : Set E :=
  {Z | ∀ g : G,
    chartD E E (fun x : G => x * g) 1 Z =
    chartD E E (fun x : G => g * x) 1 Z}

def HolMul : Prop :=
  MDifferentiable ((𝓘(ℂ,E)).prod (𝓘(ℂ,E))) 𝓘(ℂ,E)
    (fun p : G × G => p.1 * p.2)

/-- The bracket [X,Y] obtained by differentiating g ↦ Ad(g)Y at 1. -/
def groupBracket (X Y : E) : E :=
  chartD E E (fun g : G => chartD E E (conjBy g) 1 Y) 1 X

/-- One step in the derived series of a Lie ideal. -/
def derivedStep (W : Submodule ℂ E) : Submodule ℂ E :=
  Submodule.span ℂ {z : E | ∃ x ∈ W, ∃ y ∈ W, groupBracket E G x y = z}

/-- The derived series starts at W and repeatedly takes the bracket span. -/
def derivedSeries (W : Submodule ℂ E) (n : ℕ) : Submodule ℂ E :=
  Nat.rec (motive := fun _ => Submodule ℂ E) W
    (fun _ V => derivedStep E G V) n

/-- Semisimplicity in the zero-solvable-radical definition.
The first condition on W is the Lie ideal condition. -/
def Semisimple : Prop :=
  ∀ W : Submodule ℂ E,
    (∀ x y : E, y ∈ W → groupBracket E G x y ∈ W) →
    (∃ n : ℕ, derivedSeries E G W n = ⊥) → W = ⊥

/-- The linear subspace fixed by all adjoint transformations. -/
def adjointFixed : Submodule ℂ E where
  carrier := {Y : E | ∀ g : G, chartD E E (conjBy g) 1 Y = Y}
  zero_mem' := by
    intro g
    exact map_zero _
  add_mem' := by
    intro X Y hX hY g
    rw [map_add, hX g, hY g]
  smul_mem' := by
    intro a X hX g
    rw [map_smul, hX g]

end LieDefinitions

/-- Ordinary complex coordinates of a point of the algebraic torus. -/
def torusVec {r : ℕ} (t : Torus r) : Vec r := fun j => (t j : ℂ)

def asPoint {r : ℕ} {S : Type*} (a : Torus r × S) : Vec r × S :=
  (torusVec a.1, a.2)

section QuotientDefinitions

variable (E F : Type*)
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
  {r : ℕ}

/-- A branch of the inverse of a quotient chart at a specified lift.
Only the germs at the two indicated points are constrained. -/
def QuotientBranch (q : Torus r × S →* G) (Q : Vec r × S → G)
    (a : Torus r × S) (p : G → Torus r × S) : Prop :=
  p (q a) = a ∧
  MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r)
    (fun g : G => torusVec (p g).1) (q a) ∧
  MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun g : G => (p g).2) (q a) ∧
  (∀ᶠ g in 𝓝 (q a), q (p g) = g) ∧
  (∀ᶠ y in 𝓝 (asPoint a), asPoint (p (Q y)) = y)

/-- A finite central quotient with its quotient complex manifold atlas.
Q is the quotient map written on the open locus of nonzero coordinates.
Its values off that locus have no role in the definition. -/
def FiniteCentralQuotient (q : Torus r × S →* G) : Prop :=
  Function.Surjective q ∧ Finite q.ker ∧
  (∀ k : Torus r × S, q k = 1 → ∀ x : Torus r × S, k * x = x * k) ∧
  ∃ Q : Vec r × S → G,
    (∀ a : Torus r × S, Q (asPoint a) = q a) ∧
    (∀ a : Torus r × S,
      MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (asPoint a)) ∧
    ∀ a : Torus r × S, ∃ p : G → Torus r × S, QuotientBranch E F q Q a p

end QuotientDefinitions

/-- The finite central product convention G = ((ℂˣ)^r × S)/F.
S is a finite-dimensional complex Lie group with semisimple Lie algebra.
The finite central subgroup F is the kernel of q. -/
def IsComplexReductive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (G : Type u) [Group G] [TopologicalSpace G] [ChartedSpace E G] : Prop :=
  HolMul E G ∧
  MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun g : G => g⁻¹) ∧
  ∃ (r n : ℕ) (S : Type u) (gs : Group S) (ts : TopologicalSpace S),
    letI : Group S := gs
    letI : TopologicalSpace S := ts
    ∃ cs : ChartedSpace (Vec n) S,
      letI : ChartedSpace (Vec n) S := cs
      T2Space S ∧ SecondCountableTopology S ∧
      IsManifold 𝓘(ℂ,Vec n) ∞ S ∧ HolMul (Vec n) S ∧
      MDifferentiable 𝓘(ℂ,Vec n) 𝓘(ℂ,Vec n) (fun s : S => s⁻¹) ∧
      Semisimple (Vec n) S ∧
      ∃ q : Torus r × S →* G, FiniteCentralQuotient E (Vec n) q

section Adjoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

private lemma holRight (hm : HolMul E G) (g : G) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x * g) := by
  have hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x) :=
    mdifferentiable_id
  have hk : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun _ : G => g) :=
    mdifferentiable_const
  have hp : MDifferentiable 𝓘(ℂ,E) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
      (fun x : G => (x, g)) := fun x => (hi x).prodMk (hk x)
  unfold HolMul at hm
  exact hm.comp hp

private lemma holLeft (hm : HolMul E G) (g : G) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => g * x) := by
  have hi : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun x : G => x) :=
    mdifferentiable_id
  have hk : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (fun _ : G => g) :=
    mdifferentiable_const
  have hp : MDifferentiable 𝓘(ℂ,E) ((𝓘(ℂ,E)).prod (𝓘(ℂ,E)))
      (fun x : G => (g, x)) := fun x => (hk x).prodMk (hi x)
  unfold HolMul at hm
  exact hm.comp hp

private lemma holConj (hm : HolMul E G) (g : G) :
    MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) (conjBy g) :=
  (holRight hm g⁻¹).comp (holLeft hm g)

/-- Bi-invariance implies invariance under the adjoint action. -/
private lemma fixed_of_central (hm : HolMul E G) {Z : E}
    (hz : Z ∈ centralLie E G) (g : G) :
    chartD E E (conjBy g) 1 Z = Z := by
  let l : G → G := fun x => g * x
  let r : G → G := fun x => x * g
  let v : G → G := fun x => x * g⁻¹
  have hl : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) l := holLeft hm g
  have hr : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) r := holRight hm g
  have hv : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,E) v := holRight hm g⁻¹
  have h : chartD E E (v ∘ l) 1 Z = chartD E E (v ∘ r) 1 Z := by
    rw [chartD_compAt (1 : G) (hv (l 1)) (hl 1) Z,
      chartD_compAt (1 : G) (hv (r 1)) (hr 1) Z]
    have h₁ : l 1 = g := mul_one g
    have h₂ : r 1 = g := one_mul g
    have h₃ : chartD E E r 1 Z = chartD E E l 1 Z := hz g
    rw [h₁, h₂, h₃]
  have hid : v ∘ r = id := by
    funext x
    change x * g * g⁻¹ = x
    rw [mul_assoc, mul_inv_cancel, mul_one]
  change chartD E E (v ∘ l) 1 Z = Z
  rw [h, hid, chartD_id]

/-- The fixed subspace is an abelian Lie ideal, so it vanishes in a
semisimple Lie algebra. Its first derived subspace is zero. -/
private lemma fixed_zero (hss : Semisimple E G) (Y : E)
    (hY : ∀ g : G, chartD E E (conjBy g) 1 Y = Y) : Y = 0 := by
  let W := adjointFixed E G
  have hb (x y : E) (hy : y ∈ W) : groupBracket E G x y = 0 := by
    have he : (fun g : G => chartD E E (conjBy g) 1 y) =
        fun _ : G => y := funext (fun g => hy g)
    unfold groupBracket
    rw [he]
    unfold chartD
    rw [mfderiv_const] <;> rfl
  have hW : W = ⊥ := by
    unfold Semisimple at hss
    refine hss W ?_ ?_
    · intro x y hy
      rw [hb x y hy]
      exact W.zero_mem
    · refine ⟨1, ?_⟩
      change derivedStep E G W = ⊥
      refine le_antisymm ?_ bot_le
      unfold derivedStep
      apply Submodule.span_le.mpr
      rintro z ⟨x, _, y, hy, hz⟩
      rw [← hz, hb x y hy] <;> exact (⊥ : Submodule ℂ E).zero_mem
  have hy : Y ∈ W := hY
  rw [hW] at hy
  simpa only [Submodule.mem_bot] using hy

end Adjoint

section TangentSeparation

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {S : Type*} [TopologicalSpace S] [ChartedSpace F S]
  {r : ℕ}

/-- The second component of a local lift of a central tangent vector
is fixed by every adjoint transformation of S. The intertwining of
conjugations follows from the inverse identities of the chart. -/
private lemma lift_fixed [Group S]
    (q : Torus r × S →* G) (Q : Vec r × S → G) (p : G → Torus r × S)
    (he : ∀ x : Torus r × S, Q (asPoint x) = q x)
    (hp : p 1 = 1)
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r)
      (fun x : G => torusVec (p x).1) 1)
    (hs : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) (fun x : G => (p x).2) 1)
    (hr : ∀ᶠ x in 𝓝 (1 : G), q (p x) = x)
    (hl : ∀ᶠ y in 𝓝 (asPoint (1 : Torus r × S)), asPoint (p (Q y)) = y)
    (hm : HolMul E G) (hmS : HolMul F S)
    {Z : E} (hz : Z ∈ centralLie E G) (a : S) :
    chartD F F (conjBy a) 1 (chartD E F (fun x : G => (p x).2) 1 Z) =
      chartD E F (fun x : G => (p x).2) 1 Z := by
  let t : G → Vec r := fun x => torusVec (p x).1
  let s : G → S := fun x => (p x).2
  let b : G := q (1, a)
  have hs1 : s 1 = 1 := by
    change (p 1).2 = 1
    rw [hp]
    rfl
  have hcg := holConj hm b
  have hcs := holConj hmS a
  have ds : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s 1 := hs
  have hk : ContinuousAt (fun x : G => (t x, conjBy a (s x))) 1 :=
    ht.continuousAt.prodMk ((hcs (s 1)).continuousAt.comp ds.continuousAt)
  have hk' : Tendsto (fun x : G => (t x, conjBy a (s x))) (𝓝 1)
      (𝓝 (asPoint (1 : Torus r × S))) := by
    have h₁ : (t 1, conjBy a (s 1)) = asPoint (1 : Torus r × S) := by
      rw [hs1, conjBy_one]
      change (torusVec (p 1).1, (1 : S)) = _
      rw [hp]
      rfl
    rw [← h₁]
    exact hk
  have hform (x : G) (hx : q (p x) = x) :
      Q (t x, conjBy a (s x)) = conjBy b x := by
    have epair : ((p x).1, conjBy a ((p x).2)) =
        ((1 : Torus r), a) * p x * ((1 : Torus r), a)⁻¹ := by
      apply Prod.ext
      · change (p x).1 = 1 * (p x).1 * (1 : Torus r)⁻¹
        rw [one_mul, inv_one, mul_one]
      · rfl
    calc
      Q (t x, conjBy a (s x)) = q ((p x).1, conjBy a ((p x).2)) :=
        he ((p x).1, conjBy a ((p x).2))
      _ = conjBy b x := by
        rw [epair, map_mul, map_mul, map_inv, hx]
        rfl
  have hgerm : (s ∘ conjBy b) =ᶠ[𝓝 (1 : G)] (conjBy a ∘ s) := by
    apply ((hk'.eventually hl).and hr).mono
    intro x hx
    have h₂ := congrArg (fun w : Vec r × S => w.2) hx.1
    change s (Q (t x, conjBy a (s x))) = conjBy a (s x) at h₂
    rw [hform x hx.2] at h₂
    exact h₂
  have hder := chartD_congr (E := E) (F := F) hgerm Z
  have hsb : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s (conjBy b 1) := by
    rw [conjBy_one]
    exact ds
  rw [chartD_compAt (1 : G) hsb (hcg 1) Z,
    chartD_compAt (1 : G) (hcs (s 1)) ds Z,
    conjBy_one, fixed_of_central hm hz b, hs1] at hder
  exact hder.symm

/-- Differentiating the local right inverse identity proves that the
differential of a local section is injective. -/
private lemma zero_of_lift
    (Q : Vec r × S → G) (t : G → Vec r) (s : G → S)
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r) t 1)
    (hs : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) s 1)
    (hQ : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (t 1, s 1))
    (he : (Q ∘ (fun x : G => (t x, s x))) =ᶠ[𝓝 (1 : G)] id)
    (Z : E) (ht0 : chartD E (Vec r) t 1 Z = 0)
    (hs0 : chartD E F s 1 Z = 0) : Z = 0 := by
  have h := chartD_congr (E := E) (F := E) he Z
  rw [chartD_id] at h
  unfold chartD at h
  rw [mfderiv_comp (1 : G) hQ (ht.prodMk hs), mfderiv_prodMk ht hs] at h
  change mfderiv ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,F))) 𝓘(ℂ,E) Q (t 1, s 1)
    (chartD E (Vec r) t 1 Z, chartD E F s 1 Z) = Z at h
  rw [ht0, hs0] at h
  exact h.symm.trans (map_zero _)

end TangentSeparation

section CharacterDescent

/-- Coordinate characters raised to the order of the kernel descend
through q. Independence of the lift follows from Lagrange's theorem. -/
private lemma descended_characters
    {G S : Type*} [Group G] [Group S] {r : ℕ}
    (q : Torus r × S →* G) (hsur : Function.Surjective q)
    (hfin : Finite q.ker) :
    ∃ m : ℕ, 0 < m ∧ ∀ j : Fin r, ∃ χ : G →* ℂ,
      ∀ x : Torus r × S, χ (q x) = (torusVec x.1 j) ^ m := by
  classical
  let _ : Finite q.ker := hfin
  let _ : Fintype q.ker := Fintype.ofFinite q.ker
  let m := Fintype.card q.ker
  refine ⟨m, Fintype.card_pos, ?_⟩
  intro j
  let f : Torus r × S →* ℂˣ :=
    { toFun := fun x => (x.1 j) ^ m
      map_one' := by
        change (1 : ℂˣ) ^ m = 1
        exact one_pow m
      map_mul' := by
        intro x y
        change (x.1 j * y.1 j) ^ m = (x.1 j) ^ m * (y.1 j) ^ m
        exact mul_pow _ _ _ }
  have hker (x : Torus r × S) (hx : q x = 1) : f x = 1 := by
    let k : q.ker := ⟨x, hx⟩
    let φ : q.ker →* ℂˣ :=
      { toFun := fun y => (y.val.1 j)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hk : k ^ m = 1 := pow_card_eq_one
    change φ k ^ m = 1
    rw [← map_pow, hk, map_one]
  let u : G → Torus r × S := fun g => Classical.choose (hsur g)
  have hu (g : G) : q (u g) = g := Classical.choose_spec (hsur g)
  have hdesc (x : Torus r × S) : f (u (q x)) = f x := by
    have h := hker (u (q x) * x⁻¹) (by
      rw [map_mul, map_inv, hu, mul_inv_cancel])
    rw [map_mul, map_inv] at h
    exact mul_inv_eq_one.mp h
  let χ : G →* ℂˣ :=
    { toFun := fun g => f (u g)
      map_one' := by
        simpa only [map_one] using hdesc (1 : Torus r × S)
      map_mul' := by
        intro a b
        have h := hdesc (u a * u b)
        rw [map_mul q, hu, hu, map_mul f] at h
        exact h }
  let v : ℂˣ →* ℂ :=
    { toFun := fun a => (a : ℂ)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨v.comp χ, ?_⟩
  intro x
  change v (χ (q x)) = v (x.1 j) ^ m
  have h : χ (q x) = (x.1 j) ^ m := hdesc x
  rw [h, map_pow]

private lemma character_germ
    {G S : Type*} [Group G] [TopologicalSpace G] [Group S]
    {r m : ℕ} {j : Fin r} {q : Torus r × S →* G}
    {χ : G →* ℂ} (hχ : ∀ x : Torus r × S, χ (q x) = (torusVec x.1 j) ^ m)
    {p : G → Torus r × S} {a : G}
    (hr : ∀ᶠ x in 𝓝 a, q (p x) = x) :
    (fun x : G => χ x) =ᶠ[𝓝 a] (fun x => (torusVec (p x).1 j) ^ m) := by
  apply hr.mono
  intro x hx
  exact (congrArg (fun y : G => χ y) hx).symm.trans (hχ (p x))

/-- Continuity of a descended character follows in every quotient chart. -/
private lemma character_continuous
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {S : Type*} [Group S] [TopologicalSpace S] [ChartedSpace F S]
    {r m : ℕ} {j : Fin r} {q : Torus r × S →* G}
    {Q : Vec r × S → G} (hsur : Function.Surjective q)
    (hb : ∀ a : Torus r × S, ∃ p : G → Torus r × S, QuotientBranch E F q Q a p)
    {χ : G →* ℂ} (hχ : ∀ x : Torus r × S, χ (q x) = (torusVec x.1 j) ^ m) :
    Continuous (fun x : G => χ x) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨a, rfl⟩ := hsur x
  obtain ⟨p, hp, ht, _, hr, _⟩ := hb a
  have he := character_germ hχ hr
  have ev : Continuous (fun z : Vec r => z j) := continuous_apply j
  have hcont : ContinuousAt (fun y : G => (torusVec (p y).1 j) ^ m) (q a) :=
    (ev.continuousAt.comp ht.continuousAt).pow m
  have hlim : Tendsto (fun y : G => (torusVec (p y).1 j) ^ m) (𝓝 (q a))
      (𝓝 ((torusVec (p (q a)).1 j) ^ m)) := hcont
  have h := hlim.congr' he.symm
  rw [hp, ← hχ a] at h
  exact h

end CharacterDescent

section Differentiation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
  {Z : E} {c : ℂ →+ Additive G}

private lemma alongDerivativeAt
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {p : G → F} (hc : Generates E G Z c)
    (hp : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) p 1) :
    HasDerivAt (fun t : ℂ => p (evalLine c t)) (chartD E F p 1 Z) 0 := by
  have hp' : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,F) p (evalLine c 0) := by
    rw [evalLine_zero]
    exact hp
  have e := chartD_compAt (0 : ℂ) hp' (hc.1 0) (1 : ℂ)
  rw [evalLine_zero, hc.2] at e
  have hd : DifferentiableAt ℂ (p ∘ evalLine c) 0 := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact hp'.comp 0 (hc.1 0)
  have h : deriv (p ∘ evalLine c) 0 = chartD E F p 1 Z := by
    rw [← e]
    unfold chartD
    rw [mfderiv_eq_fderiv]
    rfl
  rw [← h]
  exact hd.hasDerivAt

private lemma coordinate_derivative
    {r : ℕ} {t : G → Vec r}
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r) t 1)
    (hc : Generates E G Z c) (j : Fin r) :
    HasDerivAt (fun z : ℂ => t (evalLine c z) j)
      ((chartD E (Vec r) t 1 Z) j) 0 := by
  let pr : Vec r →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hpr : MDifferentiable 𝓘(ℂ,Vec r) 𝓘(ℂ,ℂ) pr := by
    rw [mdifferentiable_iff_differentiable]
    exact pr.differentiable
  have h := alongDerivativeAt hc ((hpr (t 1)).comp (1 : G) ht)
  rw [chartD_compAt (1 : G) (hpr (t 1)) ht Z] at h
  have he : chartD (Vec r) ℂ pr (t 1) (chartD E (Vec r) t 1 Z) =
      (chartD E (Vec r) t 1 Z) j := by
    unfold chartD
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  rw [he] at h
  exact h

/-- At a point where the function has value one, differentiating its
m-th power multiplies its differential by m. -/
private lemma power_at_one (f : ℂ → ℂ) {a : ℂ}
    (h0 : f 0 = 1) (hd : HasDerivAt f a 0) (m : ℕ) :
    HasDerivAt (fun z => f z ^ m) ((m : ℂ) * a) 0 := by
  induction m with
  | zero =>
      simpa only [pow_zero, Nat.cast_zero, zero_mul] using
        (hasDerivAt_const (0 : ℂ) (1 : ℂ))
  | succ m ih =>
      have h := ih.mul hd
      have he : ((fun z : ℂ => f z ^ m) * f) =
          (fun z : ℂ => f z ^ (m + 1)) := by
        funext z
        exact (pow_succ (f z) m).symm
      rw [he] at h
      simp only [h0, one_pow, mul_one, one_mul, Nat.cast_succ,
        add_mul, add_comm] at h ⊢
      exact h

private lemma character_derivative
    {r m : ℕ} {j : Fin r} {t : G → Vec r} {χ : G →* ℂ}
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r) t 1)
    (ht1 : t 1 = 1)
    (hval : (fun x : G => χ x) =ᶠ[𝓝 (1 : G)] (fun x => (t x j) ^ m))
    (hc : Generates E G Z c) :
    HasDerivAt (fun z : ℂ => χ (evalLine c z))
      ((m : ℂ) * (chartD E (Vec r) t 1 Z) j) 0 := by
  have h0 : t (evalLine c 0) j = 1 := by
    rw [evalLine_zero, ht1]
    rfl
  have hpow := power_at_one (fun z : ℂ => t (evalLine c z) j) h0
    (coordinate_derivative ht hc j) m
  have hlim : Tendsto (evalLine c) (𝓝 (0 : ℂ)) (𝓝 (1 : G)) := by
    have h : Tendsto (evalLine c) (𝓝 (0 : ℂ)) (𝓝 (evalLine c 0)) :=
      (hc.1 0).continuousAt
    rw [evalLine_zero] at h
    exact h
  have he : (fun z : ℂ => χ (evalLine c z)) =ᶠ[𝓝 (0 : ℂ)]
      (fun z => (t (evalLine c z) j) ^ m) :=
    hlim.eventually (show ∀ᶠ x in 𝓝 (1 : G), χ x = (t x j) ^ m from hval)
  exact hpow.congr_of_eventuallyEq he

end Differentiation

private lemma chain_deriv
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {u : ℂ → ℂ} {f : ℂ → B} {x b : ℂ} {v : B}
    (hu : HasDerivAt u b x) (hf : HasDerivAt f v (u x)) :
    HasDerivAt (fun t => f (u t)) (b • v) x := by
  have h := hf.scomp x hu
  exact h

private lemma integrating_factor
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {u : ℂ → ℂ} {f : ℂ → B} {x a : ℂ}
    (hu : HasDerivAt u (u x * (-a)) x)
    (hf : HasDerivAt f (a • f x) x) :
    HasDerivAt (fun t => u t • f t) 0 x := by
  have h := hu.smul hf
  simp only [smul_smul, mul_neg, neg_smul, add_neg_cancel] at h
  exact h

/-- Integration of an infinitesimal character along a complex
one-parameter subgroup using the integrating factor exp(-za). -/
private lemma exponential_line {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    (f : ℂ → A) (h0 : f 0 = 1)
    (hm : ∀ s t : ℂ, f (s + t) = f s * f t)
    (a : ℂ) (hd : HasDerivAt f (a • (1 : A)) 0) (z : ℂ) :
    f z = Complex.exp (z * a) • (1 : A) := by
  have df (x : ℂ) : HasDerivAt f (a • f x) x := by
    have hd0 : HasDerivAt f (a • (1 : A)) (x - x) := by
      rw [sub_self]
      exact hd
    have ds : HasDerivAt (fun t : ℂ => t - x) 1 x :=
      (hasDerivAt_id' x).sub_const x
    have hs : HasDerivAt (fun t : ℂ => f (t - x)) (a • (1 : A)) x := by
      have h := chain_deriv ds hd0
      rw [one_smul] at h
      exact h
    have h := hs.mul_const (f x)
    have he : (fun t : ℂ => f (t - x) * f x) = f := by
      funext t
      rw [← hm, sub_add_cancel]
    rw [he, smul_mul_assoc, one_mul] at h
    exact h
  let u : ℂ → A := fun t => Complex.exp (t * (-a)) • f t
  have du (x : ℂ) : HasDerivAt u 0 x := by
    have dk : HasDerivAt (fun t : ℂ => t * (-a)) (-a) x := by
      simpa only [one_mul] using (hasDerivAt_id' x).mul_const (-a)
    have de : HasDerivAt (fun t : ℂ => Complex.exp (t * (-a)))
        (Complex.exp (x * (-a)) * (-a)) x := by
      have h := chain_deriv dk (Complex.hasDerivAt_exp (x * (-a)))
      rw [smul_eq_mul, mul_comm (-a)] at h
      exact h
    have h := integrating_factor (a := a) de (df x)
    exact h
  have hu : u z = u 0 :=
    is_const_of_deriv_eq_zero (fun x => (du x).differentiableAt)
      (fun x => (du x).deriv) z 0
  have hu1 : u z = (1 : A) := hu.trans (by simp [u, h0])
  have H := congrArg (fun b : A => Complex.exp (z * a) • b) hu1
  simpa only [u, smul_smul, ← Complex.exp_add, mul_neg, add_neg_cancel,
    Complex.exp_zero, one_smul] using H

/-- A continuous complex character of a compact subgroup takes values
in the unit circle. Translate a maximizer of its norm in both directions. -/
private lemma character_norm_one
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →* ℂ) (hχ : Continuous (fun g : G => χ g))
    {L : Subgroup G} (hL : IsCompact (L : Set G))
    {x : G} (hx : x ∈ L) : ‖χ x‖ = 1 := by
  obtain ⟨y, hy, hmax⟩ := hL.exists_isMaxOn
    (show (L : Set G).Nonempty from ⟨1, L.one_mem⟩) hχ.norm.continuousOn
  have hpos : 0 < ‖χ y‖ := by
    have h : ‖χ (1 : G)‖ ≤ ‖χ y‖ := hmax L.one_mem
    rw [map_one, norm_one] at h
    exact lt_of_lt_of_le zero_lt_one h
  have upper : ‖χ x‖ * ‖χ y‖ ≤ ‖χ y‖ := by
    have h : ‖χ (x * y)‖ ≤ ‖χ y‖ := hmax (L.mul_mem hx hy)
    rw [map_mul, norm_mul] at h
    exact h
  have lower : ‖χ y‖ ≤ ‖χ x‖ * ‖χ y‖ := by
    calc
      ‖χ y‖ = ‖χ (x * (x⁻¹ * y))‖ := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = ‖χ x‖ * ‖χ (x⁻¹ * y)‖ := by rw [map_mul, norm_mul]
      _ ≤ ‖χ x‖ * ‖χ y‖ :=
        mul_le_mul_of_nonneg_left (hmax (L.mul_mem (L.inv_mem hx) hy))
          (norm_nonneg (χ x))
  apply mul_right_cancel₀ hpos.ne'
  rw [one_mul]
  exact le_antisymm upper lower

private lemma character_return_re
    {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →* ℂ) (hχ : Continuous (fun g : G => χ g))
    {L : Subgroup G} (hL : IsCompact (L : Set G))
    {c : ℂ →+ Additive G} (hc1 : evalLine c 1 ∈ L)
    {a : ℂ} (hd : HasDerivAt (fun z : ℂ => χ (evalLine c z)) a 0) :
    a.re = 0 := by
  have hd' : HasDerivAt (fun z : ℂ => χ (evalLine c z)) (a • (1 : ℂ)) 0 := by
    rw [smul_eq_mul, mul_one]
    exact hd
  have h := exponential_line (fun z : ℂ => χ (evalLine c z))
    (by rw [evalLine_zero, map_one])
    (fun z w => by rw [evalLine_add, map_mul]) a hd' 1
  have hu := character_norm_one χ hχ hL hc1
  rw [h, smul_eq_mul, mul_one, one_mul, Complex.norm_exp, Real.exp_eq_one_iff] at hu
  exact hu

/-- The two compact returns force each torus coordinate of the lifted
velocity to vanish. Complex linearity changes the velocity from a to ia. -/
private lemma coordinate_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {Z : E} {c d : ℂ →+ Additive G}
    {L : Subgroup G} (hL : IsCompact (L : Set G))
    (hc : Generates E G Z c) (hc1 : evalLine c 1 ∈ L)
    (hd : Generates E G (Complex.I • Z) d) (hd1 : evalLine d 1 ∈ L)
    {r : ℕ} (t : G → Vec r)
    (ht : MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Vec r) t 1) (ht1 : t 1 = 1)
    (m : ℕ) (hm : 0 < m) (j : Fin r) (χ : G →* ℂ)
    (hχ : Continuous (fun g : G => χ g))
    (hval : (fun x : G => χ x) =ᶠ[𝓝 (1 : G)] (fun x => (t x j) ^ m)) :
    (chartD E (Vec r) t 1 Z) j = 0 := by
  let a : ℂ := (m : ℂ) * (chartD E (Vec r) t 1 Z) j
  have hreal : a.re = 0 :=
    character_return_re χ hχ hL hc1 (character_derivative ht ht1 hval hc)
  have hi : HasDerivAt (fun z : ℂ => χ (evalLine d z)) (Complex.I * a) 0 := by
    have h := character_derivative ht ht1 hval hd
    rw [map_smul, Pi.smul_apply, smul_eq_mul,
      mul_left_comm (m : ℂ) Complex.I] at h
    exact h
  have himag := character_return_re χ hχ hL hd1 hi
  have ha : a = 0 := by
    apply Complex.ext
    · simpa using hreal
    · simpa [Complex.mul_re] using himag
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  change (m : ℂ) * (chartD E (Vec r) t 1 Z) j = 0 at ha
  exact (mul_eq_zero.mp ha).resolve_left hm'

/-- Rigidity of imaginary exponentials in the compact center.
The model space E represents the identity tangent space. The exponential
hypothesis uses the graph of a holomorphic one-parameter subgroup with
initial velocity iZ. The two generating curves may be chosen independently.
Maximality is retained in the statement, although compactness suffices
for the character argument. -/
theorem centralImaginaryReturn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {G : Type u} [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ConnectedSpace G]
    [ChartedSpace E G] [IsManifold 𝓘(ℂ,E) ∞ G]
    (hG : IsComplexReductive E G) (L : Subgroup G)
    (hL : IsMaximalCompact L) (Z : E)
    (hZ : Z ∈ subgroupLie E G L ∩ centralLie E G)
    (hreturn : ∃ y : G, ExpGraph E G (Complex.I • Z) y ∧ y ∈ L) :
    Z = 0 := by
  obtain ⟨hm, _, r, n, S, gs, ts, hpres⟩ := hG
  let _ : Group S := gs
  let _ : TopologicalSpace S := ts
  obtain ⟨cs, hS⟩ := hpres
  let _ : ChartedSpace (Vec n) S := cs
  obtain ⟨_, _, _, hmS, _, hss, q, hq⟩ := hS
  obtain ⟨hsur, hfin, _, Q, he, hQ, hb⟩ := hq
  obtain ⟨hcL, hz⟩ := hZ
  obtain ⟨c, hc, hreal⟩ := hcL
  obtain ⟨y, hexp, hy⟩ := hreturn
  obtain ⟨d, hd, hdy⟩ := hexp
  have hc1 : evalLine c 1 ∈ L := by simpa using hreal 1
  have hd1 : evalLine d 1 ∈ L := by
    rw [hdy]
    exact hy
  obtain ⟨p, hbranch⟩ := hb (1 : Torus r × S)
  unfold QuotientBranch at hbranch
  rw [map_one] at hbranch
  obtain ⟨hp, ht, hs, hr, hl⟩ := hbranch
  let t : G → Vec r := fun x => torusVec (p x).1
  let s : G → S := fun x => (p x).2
  have ht1 : t 1 = 1 := by
    change torusVec (p 1).1 = 1
    rw [hp]
    rfl
  have hs0 : chartD E (Vec n) s 1 Z = 0 := by
    apply fixed_zero hss
    exact lift_fixed q Q p he hp ht hs hr hl hm hmS hz
  have ht0 : chartD E (Vec r) t 1 Z = 0 := by
    obtain ⟨m, hmp, hchars⟩ := descended_characters q hsur hfin
    funext j
    obtain ⟨χ, hχ⟩ := hchars j
    have hcont := character_continuous hsur hb hχ
    have hval : (fun x : G => χ x) =ᶠ[𝓝 (1 : G)]
        (fun x => (t x j) ^ m) := character_germ hχ hr
    exact coordinate_zero hL.1 hc hc1 hd hd1 t ht ht1 m hmp j χ hcont hval
  have hQ1 : MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,Vec n)))
      𝓘(ℂ,E) Q (t 1, s 1) := by
    change MDifferentiableAt ((𝓘(ℂ,Vec r)).prod (𝓘(ℂ,Vec n)))
      𝓘(ℂ,E) Q (asPoint (p 1))
    rw [hp]
    exact hQ 1
  have hsec : (Q ∘ (fun x : G => (t x, s x))) =ᶠ[𝓝 (1 : G)] id := by
    apply hr.mono
    intro x hx
    exact (he (p x)).trans hx
  exact zero_of_lift Q t s ht hs hQ1 hsec Z ht0 hs0

end NzLean.NonlinearHarmonicMetrics.CentralCompactImaginaryReturn

end
