import ComplexFiberBundle.Geometry.HodgeVariation.VerticalLabelFrames
import ComplexFiberBundle.Geometry.HodgeVariation.VerticalHitchinFamily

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
    {m : ℕ} {κ₁ W : Type*} {l : CurveAtlas S κ₁}


open JointReal FamilyParam
variable {B₀ : Type*} [TopologicalSpace B₀] {N : ComplexBase B₀}
    {b : B₀ → κ → OpenPartialHomeomorph S ℂ}
    {O : FiniteSlices (Space F (X := fun _ => S) (V := fun _ => P) (fun _ => A) b (LieCharts.dolbeaultCharts (LieCharts.ofComplex e L)) 1)}
    {i : O.I} {Ω : Set (Coord (O.d i))}

/-- Fix the actual representatives and their Hitchin connections on
the central level of the marked chart before choosing the real product. -/
theorem vertical_hitchin_chart
    (hp : N.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (ho : IsOpen Ω) (hu : 0 ∈ Ω)
    (hf : families F (X := fun _ => S) (V := fun _ => P) (fun _ => A) b H 1 N
      (openParam Ω ho) (fun t => O.label i t.val))
    (C : GeometricChart (fixed F A (b (O.label i 0).1) H 1)) (x : C.D.Pts)
    (hx : C.c x = (O.label i 0).2)
    (cov : ∀ u : S, ∃ a, u ∈ (b (O.label i 0).1 a).source)
    (compat : ∀ a k u, u ∈ (b (O.label i 0).1 a).source → u ∈ (b (O.label i 0).1 k).source →
      DifferentiableAt ℂ (fun z => b (O.label i 0).1 k ((b (O.label i 0).1 a).symm z)) (b (O.label i 0).1 a u))
    (pr : Principal A D H)
    (hj : CurveCompatible (⟨b (O.label i 0).1,cov,compat⟩ : CurveAtlas S κ) D)
    (σ : Isom.Cartan L K) (ss : SemisimpleGroup G)
    (B : Module.Basis (Fin m) ℂ (Coord (Λ).dim))
    (χ : GoodFiber F A (b (O.label i 0).1) H 1 → FlatClass Λ S)
    (hχ : ∀ x, Isom.reads σ.adjoint K Λ x.val.val (χ x)) :
    let j : CurveAtlas S κ := ⟨b (O.label i 0).1,cov,compat⟩
    ∃ (l : CurveAtlas S (κ × ℂ)) (xw : Coord (O.d i) → C.D.Pts)
      (r : Coord (O.d i) → Subtype (stablePair A j.e H 1 F)),
      Refines j l Prod.fst ∧ xw 0 = x ∧ Tendsto xw (𝓝 0) (𝓝 x) ∧
      (∀ᶠ w in 𝓝 0, O.baseExpression i Sigma.fst N w = O.baseExpression i Sigma.fst N 0 →
        O.label i w = ⟨(O.label i 0).1,C.c (xw w)⟩) ∧
      (∀ w, Quot.mk _ (r w) = (C.c (xw w)).val) ∧
      ∃ U : ∀ w, FramedAtlas A l H (r w).val,
    let hg := LieCharts.complexSemisimple Λ ss
    letI : LieRing (Coord (Λ).dim) := hg.chartRing
    letI : LieAlgebra ℂ (Coord (Λ).dim) := hg.chartAlgebra
    let Q := fun w => (U w).asPrincipal pr hg B
    ∃ (p : ∀ w, HiggsData (Q w).adjoint) (J : ∀ w, PrincipalJet (Q w).adjoint)
      (c : ∀ w, HitchinConnection (p w) (J w)),
      ∀ w, (p w).H.a = (U w).table ∧ (J w).delta = (U w).principalDelta pr 1 ∧
        (∀ s : Sec (Q w).adjoint, gaugeD (p w) s = 0 → s = 0) ∧
        ∃ (y : GoodFiber F A j.e H 1) (a : Connection Λ S) (R : Set P)
          (f : Isom.Frame A) (g : κ × ℂ → ℂ → G),
          y.val.val = Quot.mk _
            (⟨_,Isom.rescale_stable (a := higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) (r w).property⟩ :
                Subtype (stablePair A j.e H 1 F)) ∧
          Quot.mk (Gauge Λ S) a = χ y ∧ Isom.Reduction A K R ∧
          Isom.Interprets A (Isom.rescale higgsFactor (r w).val) R H 1 σ.adjoint a f ∧
          (∀ i z, z ∈ (l.e i).target →
            A.R (g i z) ((U w).σ i z) ∈ R ∧ ProductChart.Into H (g i) z) ∧
          (c w).A = chernCoefficient (p w) H 1 g ∧
          (∀ i z, z ∈ (l.e i).target → ∀ h, A.R h ((U w).σ i z) ∈ R → ∀ v,
            (p w).dag i z v = adjointAt H 1 h (σ.adjoint (adjointAt H 1 h⁻¹ v))) := by
  intro j
  obtain ⟨l,xw,r,hl,hxw,ht,hq,hr,⟨U⟩⟩ := vertical_label_chart hp ho hu hf C x hx cov compat
  refine ⟨l,xw,r,hl,hxw,ht,hq,hr,U,?_⟩
  let a : Coord (O.d i) → GoodFiber F A j.e H 1 :=
    fun w => ⟨C.c (xw w),C,xw w,rfl⟩
  exact vertical_hitchin_family (j := j) pr (hl.curveCompatible hj) σ ss B χ hχ a r hr U

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

