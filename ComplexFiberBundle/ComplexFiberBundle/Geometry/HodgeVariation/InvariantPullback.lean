import ComplexFiberBundle.Geometry.HodgeVariation.InvariantGermProduct
import ComplexFiberBundle.Geometry.HodgeVariation.PartialHolCenter
import ComplexFiberBundle.Geometry.HodgeVariation.JointRealHolomorphic

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart Exponential Exponential.UnitSection CompactJet FramedJet
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]

variable [TopologicalSpace B] {U : Type*} [TopologicalSpace U]
    {Y : U → Type*} [∀ u, TopologicalSpace (Y u)]
    {M : ComplexBase U} {N : ComplexBase B} {φ : U → B}

/-- Pullback of local invariant functions on the joint space, without
assuming a lifting property for its points. Every open parameter is
allowed, as is further pullback by any analytic parameter map. -/
theorem invariant_pull_partial (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : Principal A D H) (hT : IsOpen T.region)
    (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, S ≃ₜ Y u)
    (q : T.Pts → Space F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u).symm A)
      (fun u => markedCurveCharts (a u).symm (c (φ u))) H e)
    (hq : families F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u).symm A)
      (fun u => markedCurveCharts (a u).symm (c (φ u))) H e M T q)
    {f : Joint F A c H e → Option ℂ} (hf : InvariantFunction h hg f) :
    let k := fun t => pull F (X := fun _ => S) (V := fun _ => P) (fun _ => A)
      c H e (φ := φ) (fun u => (a u).symm) (q t)
    PartialHol T (f ∘ k) ∧
      ∀ (Q : Parameter) (g : Q.Pts → T.Pts), ParamHol Q T g →
        PartialHol Q (f ∘ k ∘ g) := by
  intro k
  suffices hp : PartialHol T (f ∘ k) from ⟨hp,fun _ _ hq' => hp.precomp hq'⟩
  apply partialHol_of_center_derivatives hT
  intro t₀ z hz
  have ht := marked_invariant_transport (V := fun _ => P) (A := fun _ => A)
    hg surface (fun _ => h) hT hc hφ a q hq
  obtain ⟨hm,hol,v,fr,hv,hfr,X,_,_,hi,_,l,hl,hj,U',hu⟩ := ht.2.2 t₀
  let _ := hg.chartRing
  let _ := hg.chartAlgebra
  let ha := U'.compatible h hg (v t₀).property.1 hj
  let A' := U'.frameAtlas h ha
  let C := U'.jetCoordinates h ha hg
  obtain ⟨Y',hY,hcarry,_,harr⟩ := hu
  let w := fixedTensorAt Y'.J Y'.Φ
  have h₀ := present_center (q := k) (v := v) (A' := A') (w := w) X hi hcarry
  have ht' := present_product (q := k) (v := v) (A' := A') (w := w) X hv hi hcarry
  obtain ⟨m,n,i,W,ℓ,μ,O,s,g,hW,hμ,hw,ho,hg',hlocal,hpath⟩ :=
    hf (k t₀) z hz (v t₀) (hv t₀) (centralCurve t₀ hm hol) rfl l hl hj U' _ h₀
  let _ : ∀ a, CompactSpace (W a) := hW
  let _ : ∀ a, IsFiniteMeasure (μ a) := hμ
  obtain ⟨y,hy,dy,he,_,hder⟩ := harr i hw ℓ μ n
  obtain ⟨hp,_,_⟩ := U'.frameAtlas_principal h ha
  obtain ⟨hs,_,_,_⟩ := Raw.principalTensors Y' hY hg hp
  have hunit : ∀ᶠ t in 𝓝 t₀.val, ∀ a, ∀ x ∈ W a,
      UnitDomain C Y'.J t₀.val (i a) t x := by
    apply eventually_all.mpr
    intro a
    obtain ⟨V₀,hv₀,ho₀,_,hu₀⟩ := uniform_unit C hs X.Y.center_mem (i a)
      (isCompact_iff_compactSpace.mpr (hW a)) (hw a)
    exact (ho₀.eventually_mem hv₀).mono fun t ht₀ => hu₀ t ht₀
  have hm' : ∀ᶠ t in 𝓝 t₀.val, y t ∈ s ∧ f (k (ret t₀ t)) = some (g (y t)) := by
    have hO : O ∈ 𝓝 (y t₀.val) := by rw [hy];exact ho
    filter_upwards [he,hunit,dy.continuousAt.preimage_mem_nhds hO] with t ht₁ ht₂ ht₃
    exact hlocal _ (w t) (ht' t ht₁.1) ht₂ (y t) ht₃ ht₁.2
  have hdiff : DifferentiableAt ℂ (g ∘ y) t₀.val :=
    hder hg' (hm'.mono fun _ ht' => ht'.1) hpath
  refine ⟨g ∘ y,hdiff,?_⟩
  have hcont : ContinuousAt (fun t : T.Pts => t.val) t₀ := continuous_subtype_val.continuousAt
  filter_upwards [hcont.eventually hm'] with t ht''
  have he' := ht''.2
  rw [ret_val] at he'
  exact he'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
