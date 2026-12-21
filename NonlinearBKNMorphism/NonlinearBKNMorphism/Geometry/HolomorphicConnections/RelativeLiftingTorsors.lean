import NonlinearBKNMorphism.Geometry.HolomorphicConnections.ComplexConnections
import NonlinearBKNMorphism.Geometry.DolbeaultOperators.DolbeaultAffine
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-
Li–Sheng, Nonlinear Riemann–Hilbert correspondence, arXiv:2602.13838v3,
§2, Corollary 2.19 (cor:RH_LC_space), source line 695.

The parent is Corollary 2.19. The step missing from the individual
splitting and translation results is descent of the two blocks together.
We use adapted charts of a general complex fiber bundle, retaining both
base derivatives of the vertical coordinate change. The lifting tests
are the fiberwise holomorphicity tests in the local bracket formulas
preceding the corollary. No global reference connection is assumed.
The later geometric comparison in Theorem 1.16 = 6.32 remains separate.
-/

noncomputable section

open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.ComplexConnections
open scoped ContDiff

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

namespace NzLean.ComplexGeometry

universe u uX uS uI uK

namespace C219

/-- Forget the conjugate scalar structure on a vector. -/
def unbarVector {W : Type u} [AddCommGroup W] [Module ℂ W]
    (w : Conj W) : W := w

section Conjugation

variable {D W : Type u} [AddCommGroup D] [Module ℂ D]
  [AddCommGroup W] [Module ℂ W]

/-- Conjugation moves the bar from the target to the source. -/
def barInput (L : D →ₗ[ℂ] Conj W) : Conj D →ₗ[ℂ] W where
  toFun b := unbarVector (L (unbarVector b))
  map_add' b d := by
    change L (unbarVector b + unbarVector d) = L (unbarVector b) + L (unbarVector d)
    exact map_add L _ _
  map_smul' c b := by
    change unbarVector (L (star c • unbarVector b)) = c • unbarVector (L (unbarVector b))
    calc
      _ = star (star c) • unbarVector (L (unbarVector b)) :=
        congrArg (fun z : Conj W => unbarVector z) (map_smul L (star c) (unbarVector b))
      _ = _ := by rw [star_star]

def barOutput (L : Conj D →ₗ[ℂ] W) : D →ₗ[ℂ] Conj W where
  toFun b := toConj (L (toConj b))
  map_add' b d := by
    change L (toConj b + toConj d) = L (toConj b) + L (toConj d)
    exact map_add L _ _
  map_smul' c b := by
    have e : toConj (c • b) = star c • toConj b := by
      change c • b = star (star c) • b
      rw [star_star]
    change L (toConj (c • b)) = star c • L (toConj b)
    rw [e, map_smul]

end Conjugation

section LocalSplittings

variable (U V : Type u) [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

abbrev HolPart := RightInverse (LinearMap.fst ℂ U V)

abbrev BarPart := DolbeaultOperator (LinearMap.fst ℂ U V)

/-- The full complexified horizontal lift over the holomorphic base summand. -/
abbrev Full10 :=
  {c : U →ₗ[ℂ] ((U × V) × Conj (U × V)) //
    (∀ b, (c b).1.1 = b) ∧ (∀ b, (unbarVector (c b).2).1 = 0)}

/-- The full horizontal lift over the antiholomorphic base summand. -/
abbrev Full01 :=
  {c : Conj U →ₗ[ℂ] ((U × V) × Conj (U × V)) //
    (∀ b, (c b).1.1 = 0) ∧
    (∀ b, (unbarVector (c b).2).1 = unbarVector b)}

/-- In the quotient by the conjugate vertical tangent space the target
has coordinates (U × V) × Conj U. This is a splitting on both summands. -/
abbrev FullSum :=
  {q : (U × Conj U) →ₗ[ℂ] ((U × V) × Conj U) //
    (∀ b, (q b).1.1 = b.1) ∧ (∀ b, (q b).2 = b.2)}

/-- The induced almost connection and the Dolbeault operator of the
conjugate determine the original lift, including its mixed block. -/
def separate10 : Full10 U V ≃ HolPart U V × BarPart U V where
  toFun c :=
    (⟨(LinearMap.fst ℂ (U × V) (Conj (U × V))).comp c.val,
      fun b => c.property.1 b⟩,
     ⟨(barInput ((LinearMap.snd ℂ (U × V) (Conj (U × V))).comp c.val)).prod
        (LinearMap.id : Conj U →ₗ[ℂ] Conj U),
      fun b => c.property.2 (unbarVector b), fun _ => rfl⟩)
  invFun t :=
    ⟨t.1.val.prod (barOutput ((LinearMap.fst ℂ (U × V) (Conj U)).comp t.2.val)),
      fun b => t.1.property b, fun b => t.2.property.1 (toConj b)⟩
  left_inv c := by
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    rfl
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro b
      rfl
    · apply Subtype.ext
      apply LinearMap.ext
      intro b
      exact Prod.ext rfl (t.2.property.2 b).symm

/-- Extract the conjugate of an ordinary right inverse using the
project's equivalence for type-preserving complexified splittings. -/
def barredLift (a : HolPart U V) : Conj U →ₗ[ℂ] Conj (U × V) :=
  (LinearMap.snd ℂ (U × V) (Conj (U × V))).comp
    (((pureSplittingEquiv (df := LinearMap.fst ℂ U V)).symm (a, a)).val.comp
      (LinearMap.inr ℂ U (Conj U)))

def separate01 : Full01 U V ≃ HolPart U V × BarPart U V where
  toFun c :=
    (⟨unconjMap ((LinearMap.snd ℂ (U × V) (Conj (U × V))).comp c.val),
      fun b => c.property.2 (toConj b)⟩,
     ⟨((LinearMap.fst ℂ (U × V) (Conj (U × V))).comp c.val).prod
        (LinearMap.id : Conj U →ₗ[ℂ] Conj U),
      fun b => c.property.1 b, fun _ => rfl⟩)
  invFun t :=
    ⟨((LinearMap.fst ℂ (U × V) (Conj U)).comp t.2.val).prod (barredLift U V t.1),
      fun b => t.2.property.1 b, fun b => t.1.property (unbarVector b)⟩
  left_inv c := by
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    rfl
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro b
      rfl
    · apply Subtype.ext
      apply LinearMap.ext
      intro b
      exact Prod.ext rfl (t.2.property.2 b).symm

/-- Restriction to the two base summands is inverse to taking their sum. -/
def separateSum : FullSum U V ≃ HolPart U V × BarPart U V where
  toFun q :=
    (⟨(LinearMap.fst ℂ (U × V) (Conj U)).comp
        (q.val.comp (LinearMap.inl ℂ U (Conj U))),
      fun b => q.property.1 (b, 0)⟩,
     ⟨q.val.comp (LinearMap.inr ℂ U (Conj U)),
      fun b => q.property.1 (0, b), fun b => q.property.2 (0, b)⟩)
  invFun t :=
    ⟨LinearMap.coprod ((LinearMap.inl ℂ (U × V) (Conj U)).comp t.1.val) t.2.val,
      fun w => by
        change (t.1.val w.1).1 + (t.2.val w.2).1.1 = w.1
        have h : (t.1.val w.1).1 = w.1 := t.1.property w.1
        have k : (t.2.val w.2).1.1 = 0 := t.2.property.1 w.2
        rw [h, k, add_zero],
      fun w => by
        change (0 : Conj U) + (t.2.val w.2).2 = w.2
        rw [zero_add, t.2.property.2]⟩
  left_inv q := by
    apply Subtype.ext
    apply LinearMap.ext
    rintro ⟨b, d⟩
    change ((q.val (b, 0)).1, (0 : Conj U)) + q.val (0, d) = q.val (b, d)
    have h : ((q.val (b, 0)).1, (0 : Conj U)) = q.val (b, 0) :=
      Prod.ext rfl (q.property.2 (b, 0)).symm
    have k : (b, (0 : Conj U)) + ((0 : U), d) = (b, d) :=
      Prod.ext (add_zero b) (zero_add d)
    rw [h, ← map_add, k]
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro b
      change t.1.val b + (t.2.val 0).1 = t.1.val b
      rw [map_zero]
      exact add_zero _
    · apply Subtype.ext
      apply LinearMap.ext
      intro d
      change (t.1.val 0, (0 : Conj U)) + t.2.val d = t.2.val d
      rw [map_zero]
      exact zero_add _

def firstCoord : HolPart U V ≃ (U →ₗ[ℂ] V) where
  toFun a := (LinearMap.snd ℂ U V).comp a.val
  invFun g := ⟨(LinearMap.id : U →ₗ[ℂ] U).prod g, fun _ => rfl⟩
  left_inv a := by
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    exact Prod.ext (a.property b).symm rfl
  right_inv g := by
    apply LinearMap.ext
    intro b
    rfl

/-- Use the local product Dolbeault operator as origin in each chart.
These origins need not agree on overlaps. -/
def secondCoords (Y : Type*) [TopologicalSpace Y] :
    (Y → BarPart U V) ≃ (Y → (Conj U →ₗ[ℂ] V)) where
  toFun d y :=
    (LinearMap.snd ℂ U V).comp
      ((LinearMap.ker (LinearMap.fst ℂ U V)).subtype.comp
        (operatorDifference (E := fun _ : Y => U × V) (B := fun _ : Y => U)
          (df := fun _ : Y => LinearMap.fst ℂ U V)
          (fun _ => canonicalDolbeault (LinearMap.fst ℂ U V)) d y))
  invFun g :=
    translateOperator (E := fun _ : Y => U × V) (B := fun _ : Y => U)
      (df := fun _ : Y => LinearMap.fst ℂ U V)
      (fun _ => canonicalDolbeault (LinearMap.fst ℂ U V))
      (fun y => ((LinearMap.inr ℂ U V).comp (g y)).codRestrict
        (LinearMap.ker (LinearMap.fst ℂ U V)) (fun _ => rfl))
  left_inv d := by
    funext y
    apply Subtype.ext
    apply LinearMap.ext
    intro b
    apply Prod.ext
    · apply Prod.ext
      · change (0 : U) + 0 = ((d y).val b).1.1
        exact (zero_add _).trans ((d y).property.1 b).symm
      · change (0 : V) + (((d y).val b).1.2 - 0) = ((d y).val b).1.2
        rw [zero_add, sub_zero]
    · change b + 0 = ((d y).val b).2
      exact (add_zero b).trans ((d y).property.2 b).symm
  right_inv g := by
    funext y
    apply LinearMap.ext
    intro b
    change ((0 : V) + g y b) - 0 = g y b
    rw [zero_add, sub_zero]

abbrev Coeff (Y : Type*) :=
  (Y → (U →ₗ[ℂ] V)) × (Y → (Conj U →ₗ[ℂ] V))

def pairCoords (Y : Type*) [TopologicalSpace Y] :
    (Y → HolPart U V × BarPart U V) ≃ Coeff U V Y where
  toFun f := ((fun y => firstCoord U V (f y).1),
    secondCoords U V Y (fun y => (f y).2))
  invFun g y := ((firstCoord U V).symm (g.1 y), (secondCoords U V Y).symm g.2 y)
  left_inv f := by
    funext y
    apply Prod.ext
    · exact (firstCoord U V).symm_apply_apply (f y).1
    · exact congrFun ((secondCoords U V Y).symm_apply_apply (fun z => (f z).2)) y
  right_inv g := by
    apply Prod.ext
    · funext y
      exact (firstCoord U V).apply_symm_apply (g.1 y)
    · exact (secondCoords U V Y).apply_symm_apply g.2

end LocalSplittings

/-- Adapted coordinate presentation of a complex fiber bundle. Total
coordinate changes are smooth and holomorphic in the fiber variable.
Their dependence on the base coordinates may be nonholomorphic. -/
structure Atlas {X : Type uX} {S : Type uS} [TopologicalSpace X] [TopologicalSpace S]
    (f : X → S) (U V : Type u) (ι : Type uI) (κ : Type uK)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V] where
  base : κ → OpenPartialHomeomorph S U
  baseCover : ∀ s : S, ∃ k, s ∈ (base k).source
  baseHol : ∀ k l, DifferentiableOn ℂ (fun s => base l ((base k).symm s))
    {s | s ∈ (base k).target ∧ (base k).symm s ∈ (base l).source}
  chart : ι → OpenPartialHomeomorph X (U × V)
  baseIndex : ι → κ
  cover : ∀ x : X, ∃ i, x ∈ (chart i).source
  above : ∀ i x, x ∈ (chart i).source → f x ∈ (base (baseIndex i)).source
  projects : ∀ i x, x ∈ (chart i).source → (chart i x).1 = base (baseIndex i) (f x)
  smoothOverlap : ∀ i j, ContDiffOn ℝ ∞ (fun p => chart j ((chart i).symm p))
    {p | p ∈ (chart i).target ∧ (chart i).symm p ∈ (chart j).source}
  holOverlap : ∀ i j (s : U),
    DifferentiableOn ℂ (fun z : V => (chart j ((chart i).symm (s, z))).2)
      {z | (s, z) ∈ (chart i).target ∧ (chart i).symm (s, z) ∈ (chart j).source}

end C219

variable {X : Type uX} {S : Type uS} [TopologicalSpace X] [TopologicalSpace S]
  {U V : Type u} {ι : Type uI} {κ : Type uK}
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U] [IsScalarTower ℝ ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]
  {f : X → S}

namespace C219.Atlas

variable (A : Atlas f U V ι κ)

/-- Each representative is defined only on its chart source. -/
abbrev Point := Σ i : ι, ↥((A.chart i).source)

abbrev Values := A.Point → U → V

abbrev Matrices := Coeff U V A.Point

abbrev Jumps := (i j : ι) → ↥((A.chart i).source ∩ (A.chart j).source) → U → V

def baseJac (i j : ι) (x : X) : U →L[ℂ] U :=
  fderiv ℂ (fun s => A.base (A.baseIndex j) ((A.base (A.baseIndex i)).symm s))
    (A.chart i x).1

def fiberJac (i j : ι) (x : X) : V →L[ℂ] V :=
  fderiv ℂ (fun z : V => (A.chart j ((A.chart i).symm ((A.chart i x).1, z))).2)
    (A.chart i x).2

def baseVariation (i j : ι) (x : X) : U →L[ℝ] V :=
  fderiv ℝ (fun s : U => (A.chart j ((A.chart i).symm (s, (A.chart i x).2))).2)
    (A.chart i x).1

/-- The two Wirtinger components of the inhomogeneous term of the
connection transformation law. -/
def shift10 : A.Jumps := fun i j x b =>
  (2 : ℂ)⁻¹ • (A.baseVariation i j x.val b -
    Complex.I • A.baseVariation i j x.val (Complex.I • b))

def shift01 : A.Jumps := fun i j x b =>
  (2 : ℂ)⁻¹ • (A.baseVariation i j x.val b +
    Complex.I • A.baseVariation i j x.val (Complex.I • b))

/-- The difference between the new coefficient evaluated on the
transformed base vector and the vertical Jacobian applied to the old
coefficient. Its kernel is exactly the tensorial transformation law. -/
def patch : A.Values →ₗ[ℂ] A.Jumps :=
  let lhs : A.Values →ₗ[ℂ] A.Jumps :=
    { toFun := fun g i j x b =>
        g ⟨j, ⟨x.val, x.property.2⟩⟩ (A.baseJac i j x.val b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let rhs : A.Values →ₗ[ℂ] A.Jumps :=
    { toFun := fun g i j x b =>
        A.fiberJac i j x.val (g ⟨i, ⟨x.val, x.property.1⟩⟩ b)
      map_add' := by
        intro g h
        funext i j x b
        exact map_add (A.fiberJac i j x.val)
          (g ⟨i, ⟨x.val, x.property.1⟩⟩ b) (h ⟨i, ⟨x.val, x.property.1⟩⟩ b)
      map_smul' := by
        intro c g
        funext i j x b
        exact map_smul (A.fiberJac i j x.val) c (g ⟨i, ⟨x.val, x.property.1⟩⟩ b) }
  lhs - rhs

def read10 : A.Matrices →ₗ[ℂ] A.Values where
  toFun w x b := w.1 x b
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def read01 : A.Matrices →ₗ[ℂ] A.Values where
  toFun w x b := w.2 x (toConj b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Represents (g : A.Values) (i : ι) (G : (U × V) × U → V) : Prop :=
  ∀ (y : (A.chart i).source) (b : U), G (A.chart i y.val, b) = g ⟨i, y⟩ b

def Smooth (g : A.Values) : Prop :=
  ∀ i, ∃ G : (U × V) × U → V,
    ContDiffOn ℝ ∞ G ((A.chart i).target ×ˢ (Set.univ : Set U)) ∧ A.Represents g i G

/-- The local lifting test. With base point and base direction fixed,
the vertical coefficient is holomorphic on the fiber chart. This is
the vanishing of the conjugate fiber derivative in the bracket formula. -/
def Regular (g : A.Values) : Prop :=
  ∀ i, ∃ G : (U × V) × U → V,
    ContDiffOn ℝ ∞ G ((A.chart i).target ×ˢ (Set.univ : Set U)) ∧
    (∀ s b : U, DifferentiableOn ℂ (fun z => G ((s, z), b))
      {z | (s, z) ∈ (A.chart i).target}) ∧ A.Represents g i G

/-- Smoothness and the fiber holomorphicity test are linear conditions. -/
def regular : Submodule ℂ A.Values where
  carrier := {g | A.Regular g}
  zero_mem' := by
    intro i
    refine ⟨fun _ => (0 : V), contDiffOn_const, ?_, fun _ _ => rfl⟩
    intro s b z hz
    exact (differentiableAt_const (0 : V)).differentiableWithinAt
  add_mem' := by
    intro g h hg hh i
    obtain ⟨G, sG, fG, eG⟩ := (show A.Regular g from hg) i
    obtain ⟨H, sH, fH, eH⟩ := (show A.Regular h from hh) i
    exact ⟨fun p => G p + H p, sG.add sH,
      fun s b => (fG s b).add (fH s b),
      fun y b => congrArg₂ (fun v w : V => v + w) (eG y b) (eH y b)⟩
  smul_mem' := by
    intro c g hg i
    obtain ⟨G, sG, fG, eG⟩ := (show A.Regular g from hg) i
    have sc : ContDiffOn ℝ ∞ (fun _ : (U × V) × U => c)
        ((A.chart i).target ×ˢ (Set.univ : Set U)) := contDiffOn_const
    refine ⟨fun p => c • G p, sc.smul sG, ?_,
      fun y b => congrArg (fun v : V => c • v) (eG y b)⟩
    intro s b
    have dc : DifferentiableOn ℂ (fun _ : V => c) {z | (s, z) ∈ (A.chart i).target} :=
      fun _ _ => (differentiableAt_const c).differentiableWithinAt
    exact dc.smul (fG s b)

def SmoothGlued (t : A.Jumps) (g : A.Values) : Prop :=
  A.Smooth g ∧ A.patch g = t

def Good (t : A.Jumps) (g : A.Values) : Prop :=
  g ∈ A.regular ∧ A.patch g = t

theorem dropHol {t : A.Jumps} {g : A.Values} (h : A.Good t g) : A.SmoothGlued t g := by
  refine ⟨?_, h.2⟩
  intro i
  obtain ⟨G, sG, _, eG⟩ := (show A.Regular g from h.1) i
  exact ⟨G, sG, eG⟩

/-- Homogeneous overlap law for a vertical-valued form. -/
def direction : Submodule ℂ A.Values := A.regular ⊓ LinearMap.ker A.patch

/-- A¹(S,f_*T_{X/S}) in adapted coordinates. The two inputs are complex
linear on U and Conj U respectively. The homogeneous laws give global
forms, and Regular gives smooth dependence and fiberwise holomorphic
vertical vector fields. -/
def oneForms : Submodule ℂ A.Matrices :=
  (A.direction.comap A.read10) ⊓ (A.direction.comap A.read01)

def Admissible (w : A.Matrices) : Prop :=
  A.Good A.shift10 (A.read10 w) ∧ A.Good A.shift01 (A.read01 w)

abbrev Level := {w : A.Matrices // A.Admissible w}

/-- Translation preserves the inhomogeneous transformation law. -/
theorem good_add {t : A.Jumps} {v g : A.Values}
    (hv : v ∈ A.direction) (hg : A.Good t g) : A.Good t (v + g) := by
  change v ∈ A.regular ∧ A.patch v = 0 at hv
  refine ⟨A.regular.add_mem hv.1 hg.1, ?_⟩
  rw [map_add, hv.2, zero_add, hg.2]

/-- Cancellation of the base derivatives gives the transgression form. -/
theorem good_sub {t : A.Jumps} {g h : A.Values}
    (hg : A.Good t g) (hh : A.Good t h) : g - h ∈ A.direction := by
  change g - h ∈ A.regular ∧ A.patch (g - h) = 0
  refine ⟨A.regular.sub_mem hg.1 hh.1, ?_⟩
  rw [map_sub, hg.2, hh.2, sub_self]

def plusLevel (v : A.oneForms) (p : A.Level) : A.Level := by
  have hv : A.read10 v.val ∈ A.direction ∧ A.read01 v.val ∈ A.direction := v.property
  refine ⟨v.val + p.val, ?_⟩
  constructor
  · rw [map_add]
    exact A.good_add hv.1 p.property.1
  · rw [map_add]
    exact A.good_add hv.2 p.property.2

def minusLevel (p q : A.Level) : A.oneForms := by
  refine ⟨p.val - q.val, ?_⟩
  change A.read10 (p.val - q.val) ∈ A.direction ∧ A.read01 (p.val - q.val) ∈ A.direction
  simp only [map_sub]
  exact ⟨A.good_sub p.property.1 q.property.1, A.good_sub p.property.2 q.property.2⟩

def tenBlocks : (A.Point → Full10 U V) ≃ (A.Point → HolPart U V × BarPart U V) :=
  Equiv.piCongrRight (fun _ : A.Point => separate10 U V)

def mixedBlocks : (A.Point → Full01 U V) ≃ (A.Point → HolPart U V × BarPart U V) :=
  Equiv.piCongrRight (fun _ : A.Point => separate01 U V)

def sumBlocks : (A.Point → FullSum U V) ≃ (A.Point → HolPart U V × BarPart U V) :=
  Equiv.piCongrRight (fun _ : A.Point => separateSum U V)

def tenCoeffs : (A.Point → Full10 U V) ≃ A.Matrices :=
  A.tenBlocks.trans (pairCoords U V A.Point)

def mixedCoeffs : (A.Point → Full01 U V) ≃ A.Matrices :=
  A.mixedBlocks.trans (pairCoords U V A.Point)

def sumCoeffs : (A.Point → FullSum U V) ≃ A.Matrices :=
  A.sumBlocks.trans (pairCoords U V A.Point)

/-- The entries are the holomorphic vertical coefficient and the
conjugate of the antiholomorphic vertical coefficient of the lift. -/
theorem ten_values (c : A.Point → Full10 U V) (x : A.Point) (b : U) :
    A.read10 (A.tenCoeffs c) x b = ((c x).val b).1.2 ∧
    A.read01 (A.tenCoeffs c) x b = (unbarVector ((c x).val b).2).2 := by
  refine ⟨rfl, ?_⟩
  change (unbarVector ((c x).val b).2).2 - (0 : V) = _
  exact sub_zero _

/-- Relatively holomorphic (1,0)-connections, with no lifting condition
imposed on the conjugate. -/
abbrev RH10 :=
  {c : A.Point → Full10 U V //
    A.Good A.shift10 (A.read10 (A.tenCoeffs c)) ∧
    A.SmoothGlued A.shift01 (A.read01 (A.tenCoeffs c))}

/-- Mixed relatively holomorphic (0,1)-connections. Only the vertical
holomorphic component of the antiholomorphic lift has the fiber test. -/
abbrev Mixed01 :=
  {c : A.Point → Full01 U V //
    A.SmoothGlued A.shift10 (A.read10 (A.mixedCoeffs c)) ∧
    A.Good A.shift01 (A.read01 (A.mixedCoeffs c))}

abbrev RHLC :=
  {c : A.Point → Full10 U V // A.Admissible (A.tenCoeffs c)}

abbrev LC :=
  {q : A.Point → FullSum U V // A.Admissible (A.sumCoeffs q)}

def connLevel : A.RHLC ≃ A.Level :=
  A.tenCoeffs.subtypeEquiv (fun _ => Iff.rfl)

def opLevel : A.LC ≃ A.Level :=
  A.sumCoeffs.subtypeEquiv (fun _ => Iff.rfl)

/-- The operator induced by projection of the lift and its conjugate. -/
def induced : A.RHLC ≃ A.LC :=
  (A.tenBlocks.trans A.sumBlocks.symm).subtypeEquiv (by
    intro c
    change A.Admissible (pairCoords U V A.Point (A.tenBlocks c)) ↔
      A.Admissible (pairCoords U V A.Point (A.sumBlocks (A.sumBlocks.symm (A.tenBlocks c))))
    rw [Equiv.apply_symm_apply])

theorem induced_apply (p : A.RHLC) (x : A.Point) (b : U) (d : Conj U) :
    ((A.induced p).val x).val (b, d) =
      (((p.val x).val b).1 + unbarVector (((p.val x).val (unbarVector d)).2), d) := by
  change (((p.val x).val b).1 + unbarVector (((p.val x).val (unbarVector d)).2),
    (0 : Conj U) + d) = _
  rw [zero_add]

theorem induced_level (p : A.RHLC) : A.opLevel (A.induced p) = A.connLevel p := by
  apply Subtype.ext
  change pairCoords U V A.Point (A.sumBlocks (A.sumBlocks.symm (A.tenBlocks p.val))) =
    pairCoords U V A.Point (A.tenBlocks p.val)
  rw [Equiv.apply_symm_apply]

/-- The action uses both types of vertical-valued one-forms. -/
def translate (v : A.oneForms) (p : A.RHLC) : A.RHLC :=
  A.connLevel.symm (A.plusLevel v (A.connLevel p))

def translateLC (v : A.oneForms) (q : A.LC) : A.LC :=
  A.opLevel.symm (A.plusLevel v (A.opLevel q))

theorem translate_coeffs (v : A.oneForms) (p : A.RHLC) :
    A.tenCoeffs (A.translate v p).val = v.val + A.tenCoeffs p.val := by
  exact congrArg (fun z : A.Level => z.val)
    (A.connLevel.apply_symm_apply (A.plusLevel v (A.connLevel p)))

theorem translate_zero (p : A.RHLC) : A.translate 0 p = p := by
  apply Subtype.ext
  apply A.tenCoeffs.injective
  rw [A.translate_coeffs]
  exact zero_add (A.tenCoeffs p.val)

theorem translate_add (v w : A.oneForms) (p : A.RHLC) :
    A.translate (v + w) p = A.translate v (A.translate w p) := by
  apply Subtype.ext
  apply A.tenCoeffs.injective
  simp only [A.translate_coeffs]
  exact add_assoc v.val w.val (A.tenCoeffs p.val)

theorem translate_unique (p q : A.RHLC) : ∃! v : A.oneForms, A.translate v p = q := by
  refine ⟨A.minusLevel (A.connLevel q) (A.connLevel p), ?_, ?_⟩
  · apply Subtype.ext
    apply A.tenCoeffs.injective
    rw [A.translate_coeffs]
    exact sub_add_cancel (A.tenCoeffs q.val) (A.tenCoeffs p.val)
  · intro v hv
    have he := A.translate_coeffs v p
    rw [hv] at he
    apply Subtype.ext
    change v.val = A.tenCoeffs q.val - A.tenCoeffs p.val
    rw [he, add_sub_cancel_right]

theorem induced_translate (v : A.oneForms) (p : A.RHLC) :
    A.induced (A.translate v p) = A.translateLC v (A.induced p) := by
  apply A.opLevel.injective
  simp only [A.induced_level, translate, translateLC, Equiv.apply_symm_apply]

/-- Combine the first block of a relatively holomorphic lift with the
second block of an independently chosen mixed relatively holomorphic lift. -/
theorem existence : Nonempty A.RHLC ↔ Nonempty A.RH10 ∧ Nonempty A.Mixed01 := by
  constructor
  · rintro ⟨p⟩
    have h : A.Admissible (A.tenCoeffs p.val) := p.property
    refine ⟨⟨⟨p.val, h.1, A.dropHol h.2⟩⟩, ?_⟩
    refine ⟨⟨A.mixedCoeffs.symm (A.tenCoeffs p.val), ?_⟩⟩
    simp only [Equiv.apply_symm_apply]
    exact ⟨A.dropHol h.1, h.2⟩
  · rintro ⟨⟨p⟩, ⟨q⟩⟩
    let w : A.Matrices := ((A.tenCoeffs p.val).1, (A.mixedCoeffs q.val).2)
    have hw : A.Admissible w := ⟨p.property.1, q.property.2⟩
    exact ⟨A.connLevel.symm ⟨w, hw⟩⟩

end C219.Atlas

/-- Li–Sheng, Corollary 2.19. The first conjunct spells out the affine
space assertion by the action laws and unique translation between any
two points, over the complex vector space of global one-forms. The
last conjunct gives the actual quotient formula and affine compatibility
of the equivalence with the space of sums of lifting operators. -/
theorem corollary219 (A : C219.Atlas f U V ι κ) :
    (Nonempty A.RHLC →
      (∀ p : A.RHLC, A.translate 0 p = p) ∧
      (∀ (v w : A.oneForms) (p : A.RHLC),
        A.translate (v + w) p = A.translate v (A.translate w p)) ∧
      (∀ (v : A.oneForms) (p : A.RHLC),
        A.tenCoeffs (A.translate v p).val = v.val + A.tenCoeffs p.val) ∧
      (∀ p q : A.RHLC, ∃! v : A.oneForms, A.translate v p = q)) ∧
    (Nonempty A.RHLC ↔ Nonempty A.RH10 ∧ Nonempty A.Mixed01) ∧
    (∃ e : A.RHLC ≃ A.LC,
      (∀ (p : A.RHLC) (x : A.Point) (b : U) (d : Conj U),
        ((e p).val x).val (b, d) =
          (((p.val x).val b).1 + C219.unbarVector
            (((p.val x).val (C219.unbarVector d)).2), d)) ∧
      (∀ (v : A.oneForms) (p : A.RHLC),
        e (A.translate v p) = A.translateLC v (e p))) := by
  exact ⟨fun _ => ⟨A.translate_zero, A.translate_add, A.translate_coeffs, A.translate_unique⟩,
    A.existence, ⟨A.induced, A.induced_apply, A.induced_translate⟩⟩

end NzLean.ComplexGeometry

end
