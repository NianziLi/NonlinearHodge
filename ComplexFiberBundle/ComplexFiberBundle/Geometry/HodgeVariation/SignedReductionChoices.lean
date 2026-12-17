import ComplexFiberBundle.Geometry.HodgeVariation.MarkedFrameSolutions
import ComplexFiberBundle.Geometry.HodgeVariation.ActualMovingFields

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

open SurfaceMarking MarkedAtlas RadialMark DiskParametrix.Projective
open SmoothModel OrbitDefect.JointReal OrbitDefect.Unramified LinearizedHodge

universe u v w uE uO

variable {X : Type u} {S : Type v} {G : Type} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)} {f : X → S}
    [T2Space G] [ConnectedSpace G]
    {A : SmoothProjectiveCurves f}
    {genus : ∀ r, ∃ g : ℕ, 2 ≤ g ∧ HasGenus (CurveFiber f r) g}
    {L : ComplexLieChart e} {s : S}

namespace RadialCoordinates.Compatible

variable {R : RadialCoordinates A genus L s}
    {κ : Type w} {c : R.Base → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ}
    (hc : R.Compatible c) (ss : SemisimpleGroup G)
    {Y : bundleLabels A genus L s ss → Type*}
    (χ : ∀ δ : bundleLabels A genus L s ss, ∀ b,
      Marked.GoodFiber (ℂ × Coord d) (rep δ).A (c b) (hodgeGroup L) 1 ≃ Y δ)
    (Hₛ : R.actualCenter ss ≃ FiberSpace L (curveCoordinates A) s)

open ComplexFiberBundle.Geometry.PeriodMaps.CompactFamilyCharts

open RelativeJoint.Coordinates
variable (K : Subgroup G) (σ : Cartan L K)
    (hh : AtOrigin ss Hₛ K σ)
    (ht : CharacterTest (R := R) (c := c) ss χ K σ)
    (δ : bundleLabels A genus L s ss)
    (O : FiniteSlices.{uO,_} (Representatives.ambient ((LieCharts.ofComplex e L).complexSemisimple ss)
      c (toModel (SmoothModel.rep δ).pr)))
    (i : O.I)

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation
open ComplexFiberBundle.Geometry.PeriodMaps.FlatPeriods
open Dirichlet Dirichlet.Parametric

variable {K σ hc ss χ Hₛ δ O i}
    {D : QuotientChart L (curveCoordinates A)} {d₀ : D.D.Pts}
    {g : ProductGerm.FiberCoordinates D s d₀}
    {u : EuclideanSpace ℂ (Fin g.n) → Coord (O.d i)}
    (V : hc.SignedCenter ss χ Hₛ K σ δ O i u (Pi.basisFun ℂ (Fin d)))
    (χ₀ : Coord (O.d i) → Coord g.n)

open ComplexFiberBundle.Geometry.Energy.HitchinFirstVariation.Connection.Product
/-- Fixed choices of a harmonic representative for the negative flat
class at the actual *moving* label. The retraction b is the identity
near zero and only serves to extend chart representatives elsewhere. -/
structure MovingLabel where
  b : Coord (O.d i) → Coord (O.d i)
  near : ∀ᶠ y in 𝓝 0, b y = y
  r : ∀ y, Subtype (stablePair (rep δ).A (hc.centerCurve (O.label i (b y)).1).e (hodgeGroup L) 1 (ℂ × Coord d))
  labels : ∀ y, Quot.mk _ (r y) = (O.label i (b y)).2.val

  read : ∀ y, ClassReading (rep δ).A (Isom.rescale (-higgsFactor) (r y).val)
    (hodgeGroup L) 1 σ.adjoint K (LieCharts.ofComplex e L) (g.value (χ₀ (b y)))

theorem moving_label
    (hq : ∀ᶠ z in 𝓝 0,
      ∀ v : Subtype (stablePair (rep δ).A (c (O.label i z).1)
          (hodgeGroup L) 1 (ℂ × Coord d)), Quot.mk _ v = (O.label i z).2.val →
      ClassReading (rep δ).A (Isom.rescale (-higgsFactor) v.val)
        (hodgeGroup L) 1 σ.adjoint K (LieCharts.ofComplex e L) (g.value (χ₀ z))) :
    Nonempty (MovingLabel (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=g) χ₀) := by
  classical
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp hq
  let b := fun y => if y ∈ U then y else 0
  have hb (y) : b y ∈ U := by
    unfold b
    split
    · assumption
    · exact h₀
  have hr (y) : ∃ r : Subtype (stablePair (rep δ).A (c (O.label i (b y)).1)
      (hodgeGroup L) 1 (ℂ × Coord d)), Quot.mk _ r = (O.label i (b y)).2.val :=
    Quot.exists_rep _
  choose r he using hr
  exact ⟨⟨b,(ho.eventually_mem h₀).mono fun y hy => ite_eq_left hy,
    r,he,fun y => hU (hb y) (r y) (he y)⟩⟩

variable (M : MovingLabel (hc:=hc) (σ:=σ) (δ:=δ) (i:=i) (g:=g) χ₀)

/-- The compact reductions already occurring in the original signed
Hodge correspondence at this label. -/
def MovingLabel.Choices (y : Coord (O.d i)) :=
  { T : Set (rep δ).Total //
    Isom.Reduction (rep δ).A K T ∧ ∃ (a : Connection (LieCharts.ofComplex e L) (CurveFiber f s)) (f' : Isom.Frame (rep δ).A),
      Quot.mk (Gauge (LieCharts.ofComplex e L) (CurveFiber f s)) a = g.value (χ₀ (M.b y)) ∧
      Isom.Interprets (rep δ).A (Isom.rescale (-higgsFactor) (M.r y).val)
        T (hodgeGroup L) 1 σ.adjoint a f' }

theorem MovingLabel.choices (y : Coord (O.d i)) : Nonempty (M.Choices χ₀ y) := by
  obtain ⟨a,ha,T,hT,f',hf⟩ := (M.read y).exists_connection
  exact ⟨⟨T,hT,a,f',ha,hf⟩⟩

end RadialCoordinates.Compatible
end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
