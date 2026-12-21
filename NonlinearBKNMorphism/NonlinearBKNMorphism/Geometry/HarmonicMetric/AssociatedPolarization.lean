import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionPolarized
import NonlinearBKNMorphism.Geometry.HarmonicMetric.ReductionRelative
import NonlinearBKNMorphism.Geometry.Correspondence.HermitianExistence
import NonlinearBKNMorphism.Analysis.Vanishing.HolomorphicPotential
import NonlinearBKNMorphism.Analysis.Bochner.InducedMetric

/-!
# The associated construction of Example 3.7

Start with the holomorphic principal quotient and the reduction, a
polarization of the model identified with the anticanonical power, and
the preservation of the model Kähler form by the compact real form.
The relative Kähler metric, the quotient Dolbeault operator, the real
Ehresmann connection and the polarizing metric are all constructed.
-/

noncomputable section
namespace NonlinearBKNMorphism.Polarized.Principal

open Filter Set Subfibrations NonlinearHodge.PaperGeometry
open ComplexFiberBundle.Geometry.KahlerFibrations.Reduction
open NzLean.RelativelyKahlerFibrations.Lemma426
open scoped Manifold ContDiff Topology
open NzLean.DifferentialGeometry.Bundle214 NzLean.ComplexGeometry.Definition21
open NzLean.DifferentialGeometry.Definition216
open ComplexFiberBundle.Geometry.ComplexBundles
open ComplexFiberBundle.Geometry.ComplexBundles.FrameAlgebra
open ComplexFiberBundle.Geometry.ComplexBundles.QuotientCoordinates
open ComplexFiberBundle.Geometry.DolbeaultOperators
open NzLean.DifferentialGeometry.Lemma232
open NonlinearBKNMorphism.Sections
open NonlinearBKNMorphism.Linearization NonlinearBKNMorphism.Linearization.Curved

open TopologicalSpace
open NzLean.RelativelyKahlerFibrations.Definition42
open Graphs Graphs.ComplexCoordinates Bochner Coupling.Global
open HarmonicMetric HarmonicMetric.VerticalDet MetricChart
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000
set_option maxSynthPendingDepth 12

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {J K R W : Type}
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  [Group J] [TopologicalSpace J] [ChartedSpace K J]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace R] [ChartedSpace W R]
  {π : PrincipalAtlas ℂ S.model H.model P.model S.carrier H.carrier P.carrier}
  {E X Y : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [MulAction H.carrier Y]
  [TopologicalSpace X] [ChartedSpace (S.model × E) X]
  [T2Space X] [SecondCountableTopology X] [IsManifold 𝓘(ℝ,S.model × E) ∞ X]
  [IsManifold 𝓘(ℂ,S.model × E) 1 X]
  [T2Space Y] [SecondCountableTopology Y] [IsManifold 𝓘(ℝ,E) ∞ Y] [IsManifold 𝓘(ℂ,E) 1 Y]
  (Q : AssociatedQuotient π E (S.model × E) Y X)
  (i : WeakReduction π J K W R)
  {F : ComplexFiberBundleOver S.model E X S.carrier Y}
  (base : Q.f = F.f) {d : QuotientDbar F}
  (hd : RealizesDbar F d)

local notation "B" => S.model
local notation "T" => P.model
local notation "G" => H.model
local notation "A" => S.model × E

open Graphs.Hamiltonian


local instance assocBase : IsManifold 𝓘(ℝ,B) ∞ S.carrier := realBaseSmooth B S.carrier
local instance assocDim : FiniteDimensional ℝ B := Module.Finite.trans (R := ℝ) ℂ B

variable (hv : ∀ x (v : verticalSpace S.model E F.f x), (F.J x v).val =
      Complex.I • (show S.model × E from v.val))

omit [IsManifold 𝓘(ℂ,E) 1 Y] in
include base hv in
theorem operator : ∃ d : QuotientDbar F, RealizesDbar F d := by
  have hf : MDifferentiable 𝓘(ℂ,A) 𝓘(ℂ,B) F.f := base ▸ Q.holF
  let T₀ := holomorphicJ F hf hv
  let _ : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (B × E) X
  obtain ⟨Z,hZ⟩ := exists_hermitian (B × E) X
  have hp : SymplecticLift.Positive F Z := by
    intro x v hv'
    rw [hv]
    exact hZ.2.2 ⟨x,v.val⟩ fun e => hv' (Subtype.ext e)
  obtain ⟨d,hd⟩ := Vanishing.PotentialSection.exists_operator T₀ hZ.1 hp hZ.2.1
  refine ⟨d,fun x v => ?_⟩
  change (Graphs.dolbeaultJ F d).endomorphism x v = _
  rw [hd]
  rfl

variable {Ω : TwoForm E Y} {Z : TwoForm (S.model × E) X}
    (g : FiberwiseKahlerMetric F) (hg : Isometric Q i base g Ω) (hz : Restricts Q i Ω Z)
    [LieGroup 𝓘(ℂ,H.model) ∞ H.carrier]

include hg hz in
theorem restricts_all : SymplecticLift.Restricts g Z := by
  intro x v w
  obtain ⟨c,hc⟩ := fiberChart_exists Q i x
  let r := c.sectionMap (Q.f x)
  let y := c.coord x
  let m := D A E c.coord x
  have he : Q.q (i.inc r,y) = x := c.inverse _ hc
  have ht (a : verticalSpace B E F.f x) :
      D E A (fun t => Q.q (i.inc r,t)) y (m a.val) = a.val :=
    c.inverse_D x hc _ (by rw [base]; exact a.property)
  have h := hz r y (m v.val) (m w.val)
  rw [he,ht,ht] at h
  have eq (t : X) (e : t = x) (a b : verticalSpace B E F.f t)
      (ha : a.val = v.val) (hb : b.val = w.val) :
      g.omegaRel.form t a b = g.omegaRel.form x v w := by
    subst t
    rw [Subtype.ext ha,Subtype.ext hb]
  exact h.trans ((hg r y _ _).symm.trans (eq _ he _ _ (ht v) (ht w)))

variable [LieGroup 𝓘(ℝ,K) ∞ J] [CompactSpace J] [T2Space J]
  [IsManifold 𝓘(ℝ,W) ∞ R] [FiniteDimensional ℝ K] [FiniteDimensional ℝ W]
  (hs : i.split)
  (hp : ∀ (y : Y) (v : E), v ≠ 0 → 0 < val Ω y ![v,Complex.I • v])
  {n : ℕ} (hn : 0 < n) (M : Bochner.Line.Atlas E Y) (hM : Anticanonical M n) (hc : M.c₁ = Ω)
  (hinv : ∀ (k : J) y v w, val Ω (i.hom k • y)
      ![D E E (fun t => i.hom k • t) y v,D E E (fun t => i.hom k • t) y w] = val Ω y ![v,w])
  [MeasurableSpace S.model] [BorelSpace S.model]
  [MeasurableSpace S.carrier] [BorelSpace S.carrier] [CompactSpace S.carrier] [Nonempty S.carrier]
  (ΩS : TwoForm S.model S.carrier) (hΩS : Subfibrations.Hermitian (baseComplex S.model S.carrier) ΩS)

include hv hs hp hn hM hc hinv in
/-- The last paragraph of Example 3.7 for an associated holomorphic
quotient. Identification of the polarizing line with the anticanonical
power is made in the model determinant frames. -/
theorem associated_polarization (hdim : 0 < Module.finrank ℂ B)
    (hclosed : ClosedPowerOn ΩS (Module.finrank ℂ B - 1)) :
    ∃ (d : QuotientDbar F) (hd : RealizesDbar F d)
      (g : FiberwiseKahlerMetric F) (L : PrincipalConnection π)
      (L' : PrincipalConnection i.bundle) (H₀ : RealConnection B E F.f),
      Isometric Q i base g Ω ∧
      (∀ r v, L.form (i.inc r) (i.di r v) = i.dhom (L'.form r v)) ∧
      (∀ r v, L.form (i.inc r) v = 0 ↔ v ∈ i.space r) ∧
      (∀ x b, H₀.lift x b = (associatedFamily Q L x).val b) ∧
      ∃ (C : BaseCover (dolbeaultJ F d)) (hC : C.toCover.Smooth)
        (N : Bochner.Line.Atlas (S.model × E) X),
        N.U = (fun x => (C.atPoint x).e.source) ∧
        (∀ j k x, N.g j k x = jacobian C j k x ^ n) ∧
        SmoothTwo N.c₁ ∧ ClosedTwo N.c₁ ∧ TypeEleven (baseComplex A X) N.c₁ ∧
        ExactTwo (N.c₁ - (n : ℝ) • (detAtlas C hC hd g).c₁) ∧
        Restricts Q i Ω N.c₁ ∧
        Induces g H₀ (fun x => bilinear (val N.c₁ x)) ∧ PreservesFiberForm g H₀ ∧
        Reduction.Symplectic F.f (fun x b => H₀.lift x b) N.c₁ ∧
        ∀ (D : BaseCover (dolbeaultJ F d)) (hD : D.toCover.Smooth) (k : FiberwiseKahlerMetric F)
          (u : SmoothSection B E F.f),
          wedgeDegree ΩS hΩS (sectionForm u (fun x => bilinear (val N.c₁ x))) =
            (n : ℝ) * tangentDegree D hD hd k ΩS hΩS u := by
  obtain ⟨d,hd⟩ := operator Q base hv
  have ho : Subfibrations.Hermitian (baseComplex E Y) Ω := by
    refine ⟨hc ▸ M.smooth_c₁,hc ▸ M.type_c₁,?_⟩
    rintro ⟨y,v⟩ h
    exact hp y v h
  obtain ⟨g,hg⟩ := fiber_metric Q i base hd Ω hinv ho (hc ▸ M.closed_c₁)
  obtain ⟨L,L',hA,_,hker,_,C,hC,N,hU,hJ,hsm,hcl,ht,hr,hsp,he⟩ :=
    degree_of_polarization Q i base hd g hg hs hp hn M hM hc ΩS hΩS hdim hclosed
  obtain ⟨H₀,hH,_⟩ := SymplecticLift.induced hsm (restricts_all Q i base g hg hr)
  have hl (x : X) (b : B) : H₀.lift x b = (associatedFamily Q L x).val b :=
    (hsp x b _).mpr ⟨H₀.right x b,fun v h => hH.orthogonal x b ⟨v,h⟩⟩
  refine ⟨d,hd,g,L,L',H₀,hg,hA,hker,hl,C,hC,N,hU,hJ,hsm,hcl,ht,
    polarization_class C hC hd g n N hU (fun j k x _ _ => hJ j k x),hr,hH,
    RestrictedMetric.preserves_of_closed F N.c₁ hsm hcl hH,?_,he⟩
  intro x b v
  change v = H₀.lift x b ↔ _
  rw [hl]
  exact hsp _ _ _

end NonlinearBKNMorphism.Polarized.Principal
