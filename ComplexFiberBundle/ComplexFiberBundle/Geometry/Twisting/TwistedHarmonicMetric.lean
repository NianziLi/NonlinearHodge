import ComplexFiberBundle.Geometry.Twisting.TwistedSimpsonOperators

import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
Li–Sheng, Definition 6.7. The two tests use the actual outputs of
Definition 6.3. The bracket formulæ below express the definitions of
integrability in §2 and of a genuine Higgs pair in §5 on the given
smooth family. In particular no complex structure on the total space
or arbitrary predicate deciding flatness is supplied by the caller.
-/

noncomputable section
open scoped Manifold ContDiff
open NzLean.VariationNonabelianHodgeStructure.Definition62
open NzLean.RelativelyKahlerFibrations.Definition41
  (IsSmoothBundleProjection FiberwiseRiemannianMetric)

namespace ComplexFiberBundle.Geometry.Twisting

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

universe u

variable {E F V X S Y : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace S] [ChartedSpace F S]
  [TopologicalSpace Y] [ChartedSpace V Y]
  [IsScalarTower ℝ ℂ F] [IsScalarTower ℝ ℂ V]
  [IsManifold 𝓘(ℝ,E) ∞ X] [IsManifold 𝓘(ℂ,F) ∞ S]
  [IsManifold 𝓘(ℝ,F) ∞ S] [IsManifold 𝓘(ℝ,V) ∞ Y]
  {q : SmoothFamily E F V X S Y}
  {A B : FiberwiseComplexStructure q}

open Simpson
open scoped Topology

namespace TwistedTest

/-- The components returned by bracketInChart are tangent vectors
in the preferred chart. At the center this identification is exact. -/
theorem frame_center (x : X) (v : E) : frame E x x v = v := by
  unfold frame
  rw [mfderiv_chartAt_eq_tangentCoordChange (mem_chart_source _ _)]
  exact tangentCoordChange_self (I := 𝓘(ℝ,E)) (v := v)
    (mem_extChartAt_source (I := 𝓘(ℝ,E)) x)

/-- The inverse image of the image of d in the complexified tangent.
Here d already takes values modulo the vertical antiholomorphic graph. -/
def anti (d : Dbar A) (x : X) (z : E × E) : Prop :=
  ∃ v : F, (antiGraph A x).mkQ z = d.value x v

/-- Test a germ, so fields need only have the indicated type near x. -/
def AntiSection (d : Dbar A) (x : X) (a : X → E × E) : Prop :=
  vectorSmoothAt E x (fun y => (a y).1) ∧
  vectorSmoothAt E x (fun y => (a y).2) ∧
  ∀ᶠ y in 𝓝 x, anti d y (a y)

/-- The complex bilinear Lie bracket. A pair (u,w) denotes (u+i w)/2,
so the bracket has an extra factor 1/2 in the same convention. -/
def bracket (x : X) (a b : X → E × E) : E × E :=
  let r := fun y => (a y).1
  let i := fun y => (a y).2
  let s := fun y => (b y).1
  let j := fun y => (b y).2
  ((2 : ℝ)⁻¹ • (bracketInChart x r s - bracketInChart x i j),
   (2 : ℝ)⁻¹ • (bracketInChart x r j + bracketInChart x i s))

/-- Involutivity of the total (0,1) tangent of d, as in §2. -/
def Integrable (d : Dbar A) : Prop :=
  ∀ (x : X) (a b : X → E × E), AntiSection d x a → AntiSection d x b →
    anti d x (bracket x a b)

/-- Apply a map to a constant holomorphic base vector in the chart at
f(x). Only the germ at x is used. Consequently different columns
correspond to commuting base vectors. -/
def column (q : SmoothFamily E F V X S Y) (b : X → F → E × E)
    (x : X) (v : F) (y : X) : E × E :=
  b y (tangentInBaseFrame (q.f x) (q.f y) v)

theorem column_center (q : SmoothFamily E F V X S Y)
    (b : X → F → E × E) (x : X) (v : F) : column q b x v x = b x v := by
  let s := q.f x
  have hi : HasFDerivAt (id : F → F) (ContinuousLinearMap.id ℝ F)
      (chartAt F s s) := (ContinuousLinearMap.id ℝ F).hasFDerivAt
  have he : (fun t : F => chartAt F s ((chartAt F s).symm t)) =ᶠ[𝓝 (chartAt F s s)] id := by
    filter_upwards [(chartAt F s).open_target.mem_nhds
      ((chartAt F s).map_source (mem_chart_source F s))] with t ht
    exact (chartAt F s).right_inv ht
  exact congrArg (b x) (congrArg (fun L : F →L[ℝ] F => L v)
    (hi.congr_of_eventuallyEq he).fderiv)

/-- Holomorphicity of (1,0) columns: the bracket with every local
(0,1) field has zero (1,0) component. This also tests vertical
(0,1) fields, hence includes relative holomorphicity. -/
def HolomorphicColumns (d : Dbar A) (b : X → F → E × E) : Prop :=
  ∀ (x : X) (v : F) (a : X → E × E), AntiSection d x a →
    anti d x (bracket x a (column q b x v))

/-- For a connection these brackets are the curvature on commuting
coordinate vectors. For a vertical Higgs field they are [θ,θ]/2. -/
def CommutingColumns (q : SmoothFamily E F V X S Y) (b : X → F → E × E) : Prop :=
  ∀ (x : X) (v w : F), bracket x (column q b x v) (column q b x w) = 0

/-- The positive vertical eigenspace, before passing to the quotient. -/
def higgsColumns (θ : AlmostHiggs B) (x : X) (v : F) : E × E :=
  let z := θ.val.toReal x v
  (z.val, -(B.J x z).val)

/-- The three zero pseudo-curvature conditions in types (0,2), (1,1)
and (2,0), including the lifting and relative conditions through the
full antiholomorphic tangent, not just its base directions. -/
def ZeroPseudoCurvature (d : Dbar B) (θ : AlmostHiggs B) : Prop :=
  Integrable d ∧ HolomorphicColumns d (higgsColumns θ) ∧
    CommutingColumns q (higgsColumns θ)

/-- Both splittings must come from the same real horizontal lift.
Its positive part is then of type (1,0) for the complex structure of d:
its conjugate belongs to the inverse image defining anti. The lift
here is the connection being tested, independent of the symplectic
origin used to produce it. No completeness requirement is imposed. -/
def FlatHolomorphic (d : Dbar A) (p : AlmostConnection A) : Prop :=
  Integrable d ∧ ∃ l : LiftField q,
    (∀ x, LiftSmoothAt false l x) ∧
    (∀ x v, liftClass A true (l x) v = d.value x v) ∧
    (∀ x v, liftClass A false (l x) v = p.value x v) ∧
    HolomorphicColumns d (fun y w => liftPair false (l y) w) ∧
    CommutingColumns q (fun y w => liftPair false (l y) w)

end TwistedTest

open TwistedTest

variable [FiniteDimensional ℝ V] {hp : ProjectionWitness q}

/-- Definition 6.7 has two kinds of input. The origin of the forward
map depends on the actual Dolbeault operator produced by (6.2). -/
inductive TwistedInput (β : RelativeTwistingMap A B)
    (dA₀ : Dbar A) (dB₀ : Dbar B) (gap : ∀ x, A.J x - B.J x ≠ 0)
    (g : FiberMetric q hp) (hB : FiberwiseKahlerFor g B) where
  | higgs (dB : Dbar B) (θ : AlmostHiggs B) (h : ZeroPseudoCurvature dB θ) (hr : SmoothRadius g A B)
      (o : Origin g (((twistedSimpsonOperatorsOfSmoothRadius β dA₀ dB₀ gap).1 dB θ g hB).1))
  | flat (dA : Dbar A) (pA : AlmostConnection A) (h : FlatHolomorphic dA pA)
      (o : Origin g dA)

inductive TwistedSource (β : RelativeTwistingMap A B)
    (dA₀ : Dbar A) (dB₀ : Dbar B) (gap : ∀ x, A.J x - B.J x ≠ 0)
    (g : FiberMetric q hp) (hB : FiberwiseKahlerFor g B) where
  | higgs (dB : Dbar B) (θ : AlmostHiggs B) (h : ZeroPseudoCurvature dB θ)
      (o : Origin g (((twistedSimpsonOperatorsOfSmoothRadius β dA₀ dB₀ gap).1 dB θ g hB).1))
  | flat (dA : Dbar A) (pA : AlmostConnection A) (h : FlatHolomorphic dA pA)
      (o : Origin g dA)

variable (β : RelativeTwistingMap A B) (dA₀ : Dbar A) (dB₀ : Dbar B)
  (gap : ∀ x, A.J x - B.J x ≠ 0)
  (g : FiberMetric q hp) (hA : FiberwiseKahlerFor g A)
  (hB : FiberwiseKahlerFor g B) (hi : TwistIsometry β g)

/-- Definition 6.7 with the auxiliary choices of revised Definition 6.3.
In each direction the chosen metric has smooth radius. Both branches
use the accepted smooth operators directly. The tests use the paper's
bracket definition of integrability (§2), with germs of all smooth
antiholomorphic sections, and the three zero conditions of §5. -/
def twistedHarmonicMetric (hr : SmoothRadius g A B)
    (src : TwistedSource β dA₀ dB₀ gap g hB) : Prop :=
  match src with
  | .higgs dB θ _ o =>
    let R := (twistedSimpsonOperatorsOfSmoothRadius β dA₀ dB₀ gap).1 dB θ g hB
    FlatHolomorphic R.1 (R.2 hi hA hr o)
  | .flat dA pA _ o =>
    let R := (twistedSimpsonOperatorsOfSmoothRadius β dA₀ dB₀ gap).2 dA pA g hA o hr
    ZeroPseudoCurvature (R.2 hi hB) R.1

/-- The raw reverse test makes sense even outside Definition 6.3's
smooth-radius domain. It asks whether the prescribed pointwise values
are realized by a smooth genuine Higgs pair. -/
def rawInverseTest (dA : Dbar A) (pA : AlmostConnection A)
    (_h : FlatHolomorphic dA pA) (o : Origin g dA) : Prop :=
  let R := inverseValues β dA₀ dB₀ dA pA g hA o
  ∃ (θ : AlmostHiggs B) (dB : Dbar B), θ.val = R.1 ∧
    dB.value = R.2 hi hB ∧ ZeroPseudoCurvature dB θ

/-- On the domain of Definition 6.3 the direct reverse test and
the more general pointwise formulation coincide. -/
theorem twistedHarmonicMetric_flat_iff (hr : SmoothRadius g A B)
    (dA : Dbar A) (pA : AlmostConnection A) (h : FlatHolomorphic dA pA)
    (o : Origin g dA) :
    twistedHarmonicMetric β dA₀ dB₀ gap g hA hB hi hr (.flat dA pA h o) ↔
    rawInverseTest β dA₀ dB₀ g hA hB hi dA pA h o := by
  let R := (twistedSimpsonOperatorsOfSmoothRadius β dA₀ dB₀ gap).2 dA pA g hA o hr
  change ZeroPseudoCurvature (R.2 hi hB) R.1 ↔ _
  constructor
  · intro hh
    exact ⟨R.1, R.2 hi hB, rfl, rfl, hh⟩
  · rintro ⟨θ, dB, hθ, hd, hh⟩
    have ht : θ = R.1 := Subtype.ext hθ
    have hb : dB = R.2 hi hB := by
      have ext : ∀ u v : Dbar B, u.value = v.value → u = v := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ he
        change a = b at he
        subst b
        rfl
      exact ext _ _ hd
    rw [← hb, ← ht]
    exact hh

omit [FiniteDimensional ℝ V] in
/-- Even without a smooth radius, realization by a Higgs pair
forces the precise regularity of the divided connection difference. -/
theorem rawInverseTest_smooth (dA : Dbar A) (pA : AlmostConnection A)
    (h : FlatHolomorphic dA pA) (o : Origin g dA)
    (hh : rawInverseTest β dA₀ dB₀ g hA hB hi dA pA h o) :
    (dividedDifference g B o.val pA).SmoothOn Set.univ := by
  obtain ⟨θ, dB, hθ, hd, _⟩ := hh
  apply (inverse_pair_iff g β dA₀ dB₀ dA o.val pA).mp
  refine ⟨θ, dB, hθ, ?_⟩
  rw [hθ]
  exact hd


/-- Definition 6.7 with the forward regularity required in (1), and
the pointwise backward criterion with no a priori smoothness assumption
on the radius. The preceding equivalence recovers the smooth-radius
definition exactly on its domain. -/
def twistedHarmonicOnInputs (src : TwistedInput β dA₀ dB₀ gap g hB) : Prop :=
  match src with
  | .higgs dB θ h hr o =>
    twistedHarmonicMetric β dA₀ dB₀ gap g hA hB hi hr (.higgs dB θ h o)
  | .flat dA pA h o =>
    rawInverseTest β dA₀ dB₀ g hA hB hi dA pA h o

theorem twistedHarmonicOnInputs_flat (hr : SmoothRadius g A B)
    (dA : Dbar A) (pA : AlmostConnection A) (h : FlatHolomorphic dA pA)
    (o : Origin g dA) :
    twistedHarmonicOnInputs β dA₀ dB₀ gap g hA hB hi (.flat dA pA h o) ↔
    twistedHarmonicMetric β dA₀ dB₀ gap g hA hB hi hr (.flat dA pA h o) :=
  (twistedHarmonicMetric_flat_iff β dA₀ dB₀ gap g hA hB hi hr dA pA h o).symm

end ComplexFiberBundle.Geometry.Twisting
end
