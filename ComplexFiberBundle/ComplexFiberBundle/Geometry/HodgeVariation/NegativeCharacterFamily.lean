import ComplexFiberBundle.Geometry.HodgeVariation.NegativeHitchinFamily
import ComplexFiberBundle.Geometry.HodgeVariation.VerticalLabelFrames
import ComplexFiberBundle.Geometry.HodgeVariation.CenteredSliceSaturation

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
    {i : O.I} [NormedAddCommGroup W]

/-- Select a genuine fixed-curve chart at a smooth central label and
realize every sufficiently small vertical character parameter
by stable frames, reading the negative flat character in the same reduction. -/
theorem negative_character_family
    (hp : N.plots (O.dom i) (Sigma.fst ∘ O.w i))
    (hc : O.CenterFamilies (families F (X := fun _ => S) (V := fun _ => P) (fun _ => A) b H 1 N))
    (h₀ : O.label i 0 ∈ range (inclusion F (X := fun _ => S) (V := fun _ => P) (fun _ => A) b H 1))
    (u : W → Coord (O.d i)) (hu : u 0 = 0) (hd : ContinuousAt u 0)
    (hπ : ∀ᶠ w in 𝓝 0, O.baseExpression i Sigma.fst N (u w) = O.baseExpression i Sigma.fst N 0)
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
    ∃ (C : GeometricChart (fixed F A j.e H 1)) (x : C.D.Pts)
      (l : CurveAtlas S (κ × ℂ)) (xw : W → C.D.Pts)
      (r : W → Subtype (stablePair A j.e H 1 F)),
      C.c x = (O.label i 0).2 ∧ Refines j l Prod.fst ∧ xw 0 = x ∧ Tendsto xw (𝓝 0) (𝓝 x) ∧
      (∀ᶠ w in 𝓝 0, O.label i (u w) = ⟨(O.label i 0).1,C.c (xw w)⟩) ∧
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
            (⟨_,Isom.rescale_stable (a := -higgsFactor)
              (by simp [higgsFactor,Complex.I_ne_zero]) (r w).property⟩ :
                Subtype (stablePair A j.e H 1 F)) ∧
          Quot.mk (Gauge Λ S) a = χ y ∧ Isom.Reduction A K R ∧
          Isom.Interprets A (Isom.rescale (-higgsFactor) (r w).val) R H 1 σ.adjoint a f ∧
          (∀ i z, z ∈ (l.e i).target →
            A.R (g i z) ((U w).σ i z) ∈ R ∧ ProductChart.Into H (g i) z) ∧
          (c w).A = chernCoefficient (p w) H 1 g ∧
          (∀ i z, z ∈ (l.e i).target → ∀ h, A.R h ((U w).σ i z) ∈ R → ∀ v,
            (p w).dag i z v = adjointAt H 1 h (σ.adjoint (adjointAt H 1 h⁻¹ v))) := by
  intro j
  have hgood : Good F A (b (O.label i 0).1) H 1 (O.label i 0).2 := by
    obtain ⟨y,hy⟩ := h₀
    rw [← hy]
    exact y.2.property
  obtain ⟨C,x,hx⟩ := hgood
  obtain ⟨Ω,ho,hz,_,hf⟩ := hc i
  obtain ⟨l,xw,r,hl,hxw,ht,hq,hr,⟨U⟩⟩ :=
    vertical_label_chart hp ho hz hf C x hx cov compat
  have ht₀ : Tendsto u (𝓝 0) (𝓝 0) := hu ▸ hd.tendsto
  refine ⟨C,x,l,xw ∘ u,r ∘ u,hx,hl,(congrArg xw hu).trans hxw,ht.comp ht₀,?_,
    fun w => hr (u w),fun w => U (u w),?_⟩
  · filter_upwards [ht₀.eventually hq,hπ] with w h h'
    exact h h'
  · let a : W → GoodFiber F A j.e H 1 :=
      fun w => ⟨C.c (xw (u w)),C,xw (u w),rfl⟩
    exact negative_hitchin_family (j := j) pr (hl.curveCompatible hj) σ ss B χ hχ
      a (r ∘ u) (fun w => hr (u w)) (fun w => U (u w))

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.FramedAtlas
end

