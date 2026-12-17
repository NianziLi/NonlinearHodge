import ComplexFiberBundle.Geometry.HodgeVariation.MovingSignedReading
open ComplexFiberBundle.Geometry.HodgeVariation.SectionResidue

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
open NonlinearHodge.PaperGeometry
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [ConnectedSpace G] {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
  {L : ComplexLieChart e} {K : Subgroup G}

variable {P E S ι κ κ₀ F : Type*} [TopologicalSpace P] [TopologicalSpace S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {A : Atlas P E S G ι} {j : CurveAtlas S κ} {D : Charts S (Fin 2 → ℝ) κ₀}
  {u : FixedTensor ι E (Coord d)} {R : Set P}
local notation "Λ" => LieCharts.ofComplex e L
local notation "H" => LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)


open ComplexFiberBundle.Geometry.HodgeVariation.LinearizedHodge
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open NzLean.VariationNonabelianHodgeStructure.HarmonicAdjointSwap



variable [CompleteSpace F] [CompactSpace S] [T2Space S] [PathConnectedSpace S]

/-- Choose a moving signed solution on the full parameter type by
using the central label outside a neighborhood where the class is read.
No regularity of the choices of frames or reductions is assumed. -/
theorem moving_signed_family {U : Type*} [TopologicalSpace U] [Zero U]
    (pr : Principal A D H) (j : U → CurveAtlas S κ)
    (hj : ∀ y, CurveCompatible (j y) D) (σ : Isom.Cartan L K) (ss : SemisimpleGroup G)
    (w : ∀ y, Fiber F A (j y).e H 1) (q : U → FlatClass Λ S)
    (hq : ∀ᶠ y in 𝓝 0, ∀ r : Subtype (stablePair A (j y).e H 1 F),
      Quot.mk _ r = (w y).val →
      Isom.ClassReading A (Isom.rescale (-higgsFactor) r.val) H 1 σ.adjoint K Λ (q y)) :
    let hg := LieCharts.complexSemisimple Λ ss
    let _ := hg.chartRing
    let _ := hg.chartAlgebra
    ∃ (b : U → U) (r : ∀ y, Subtype (stablePair A (j (b y)).e H 1 F))
      (l : U → CurveAtlas S (κ × ℂ)) (V : ∀ y, FramedAtlas A (l y) H (r y).val)
      (p : ∀ y, HiggsData ((V y).asAdjoint pr hg))
      (C : ∀ y, HitchinConnection (p y) ((V y).asJet pr hg)),
      (∀ᶠ y in 𝓝 0, b y = y) ∧
      ∀ y, Quot.mk _ (r y) = (w (b y)).val ∧ Refines (j (b y)) (l y) Prod.fst ∧
        SignedFrame (V y) pr hg σ (q (b y)) (C y) := by
  classical
  intro hg _ _
  obtain ⟨T,hT,hopen,hzero⟩ := mem_nhds_iff.mp hq
  let b (y : U) := if y ∈ T then y else 0
  have hb (y : U) : b y ∈ T := by
    unfold b
    split
    · assumption
    · exact hzero
  have he : ∀ᶠ y in 𝓝 0, b y = y :=
    (hopen.eventually_mem hzero).mono fun y hy => ite_eq_left hy
  have hr (y : U) : ∃ r : Subtype (stablePair A (j (b y)).e H 1 F),
      Quot.mk _ r = (w (b y)).val := Quot.exists_rep (w (b y)).val
  choose r hr using hr
  have Hsol (y : U) :
      ∃ (l : CurveAtlas S (κ × ℂ)) (V : FramedAtlas A l H (r y).val)
        (p : HiggsData (V.asAdjoint pr hg)) (C : HitchinConnection p (V.asJet pr hg)),
        Refines (j (b y)) l Prod.fst ∧ SignedFrame V pr hg σ (q (b y)) C := by
    obtain ⟨l,hl,V,p,C,h⟩ := moving_signed_reading pr (hj (b y)) σ ss (w (b y)) (r y)
      (hr y) (hT (hb y) (r y) (hr y))
    exact ⟨l,V,p,C,hl,h⟩
  choose l V p C Hsol using Hsol
  exact ⟨b,r,l,V,p,C,he,fun y => ⟨hr y,Hsol y⟩⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end
