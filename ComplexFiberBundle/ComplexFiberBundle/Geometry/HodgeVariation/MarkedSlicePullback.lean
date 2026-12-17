import ComplexFiberBundle.Geometry.HodgeVariation.SobolevSliceLift
import ComplexFiberBundle.Geometry.HodgeVariation.MarkedInvariantTransport
import ComplexFiberBundle.Geometry.HodgeVariation.PartialHolCenter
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

/-- Holomorphic pullback from a marked quotient in slice charts. The
test function is read only on finite-dimensional slices. This also
allows finite stabilizers and further analytic base change. -/
theorem slice_pull_partial (hg : ComplexSemisimple H e) (surface : Oriented D)
    (h : Principal A D H) (hT : IsOpen T.region)
    (hc : MarkedCoordinates N D c) (hφ : ComplexBase.Hol M N φ)
    (a : ∀ u, S ≃ₜ Y u)
    (q : T.Pts → Space F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u).symm A)
      (fun u => markedCurveCharts (a u).symm (c (φ u))) H e)
    (hq : families F (X := Y) (V := fun _ => P)
      (fun u => markedPullbackAtlas (a u).symm A)
      (fun u => markedCurveCharts (a u).symm (c (φ u))) H e M T q)
    (slices : SliceAtlas (c := c) (F := F) h hg)
    {f : Joint F A c H e → Option ℂ} (hf : slices.Hol f) :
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
  obtain ⟨Y',hY,hcarry,hn,_⟩ := hu
  let w := fixedTensorAt Y'.J Y'.Φ
  have h₀ := present_center (q := k) (v := v) (A' := A') (w := w) X hi hcarry
  have ht' := present_product (q := k) (v := v) (A' := A') (w := w) X hv hi hcarry
  obtain ⟨hp,_,_⟩ := U'.frameAtlas_principal h ha
  obtain ⟨hs,_,_,_⟩ := Raw.principalTensors Y' hY hg hp
  let J := slices (k t₀) (v t₀) (hv t₀) (centralCurve t₀ hm hol) rfl l hl hj U' _ h₀
  obtain ⟨z',hz',hd',hl'⟩ := J.lift hs X.Y.center_mem hn ht'
  have hpartial : J.product.Hol f :=
    hf _ z hz (v t₀) (hv t₀) (centralCurve t₀ hm hol) rfl l hl hj U' _ h₀
  obtain ⟨u,hu,he⟩ := hpartial
  have hu' : DifferentiableAt ℂ u (z' t₀.val) := by rw [hz']; exact hu
  have htend : Tendsto z' (𝓝 t₀.val) (𝓝 0) := by
    simpa only [ContinuousAt,hz'] using hd'.continuousAt
  refine ⟨u ∘ z',hu'.comp t₀.val hd',?_⟩
  have hcont : ContinuousAt (fun t : T.Pts => t.val) t₀ := continuous_subtype_val.continuousAt
  filter_upwards [hcont.eventually hl',hcont.eventually (htend.eventually he)] with t h₁ h₂
  change J.product.label (z' t.val) = k (ret t₀ t.val) at h₁
  rw [ret_val] at h₁
  change f (k t) = some (u (z' t.val))
  rw [← h₁]
  exact h₂

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
