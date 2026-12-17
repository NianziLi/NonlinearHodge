import ComplexFiberBundle.Geometry.HodgeVariation.CTWFiberCoordinates
import ComplexFiberBundle.Geometry.HodgeVariation.HiggsScalarNormalization
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal

open ComplexFiberBundle.Geometry.HodgeVariation
open OrbitDefect OrbitDefect.BundleTypes OrbitDefect.Marked
open Isom
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6


variable {X S G : Type*} [TopologicalSpace X] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {d : ℕ} {e : OpenPartialHomeomorph G (Coord d)}
    {f : X → S} {A : SmoothProjectiveCurves f}
    {L : ComplexLieChart e} {s : S}
    {B : QuotientChart L (curveCoordinates A)} {b : B.D.Pts}
    (g : ProductGerm.FiberCoordinates B s b)
variable {E Z ι κ η Δ Y : Type*} [TopologicalSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {V : Δ → Y → Type*} [∀ a t, TopologicalSpace (V a t)]
    (J : ∀ a t, Atlas (V a t) E (CurveFiber f s) G ι)
    (c : Y → κ → OpenPartialHomeomorph (CurveFiber f s) ℂ)
    (K : Charts G Z η) (k : η)
    (χ : ∀ t, Marked.AtBase J c K k t ≃ FiberSpace L (curveCoordinates A) s)
    (T : ComplexBase Y)


open JointReal
local notation "F₀" => (ℂ × Z)


theorem slice_character (hχ : ProductReadout J c K k χ T ∞)
    (δ : Δ) (O : FiniteSlices (Marked.Space F₀ (J δ) c K k))
    (i : O.I)
    (ho : PlotOpen O.maps (range (inclusion F₀ (J δ) c K k)))
    (hw : Saturated (families F₀ (J δ) c K k T) (O.dom i) (O.w i))
    (hi : Function.Injective (inclusion F₀ (J δ) c K k))
    (x : Marked.SmoothPart F₀ (J δ) c K k)
    (hx : O.label i 0 = inclusion F₀ (J δ) c K k x)
    {a : ℂ} (ha : a ≠ 0)
    (hc : chartPoint B b = (character J c K k χ (scaleTotal J c K k ha ⟨δ,x⟩)).val) :
    ∃ f₀ : Coord (O.d i) → Coord g.n, f₀ 0 = 0 ∧ ContDiffAt ℝ ∞ f₀ 0 ∧
      ∀ᶠ z in 𝓝 0, ∀ y : Marked.SmoothPart F₀ (J δ) c K k,
        O.label i z = inclusion F₀ (J δ) c K k y →
        g.value (f₀ z) = flatValue (character J c K k χ (scaleTotal J c K k ha ⟨δ,y⟩)) := by
  let W := (O.w i) ⁻¹' range (inclusion F₀ (J δ) c K k)
  have hW : IsOpen W := ho _ _ (O.uniformizer i)
  let P := paramPart (O.dom i) W hW
  let p : P.Pts := ⟨0,O.center i,⟨x,hx.symm⟩,rfl⟩
  have hP : IsOpen P.region := (O.op i).isOpenEmbedding_subtypeVal.isOpenMap W hW
  let j := pin (O.dom i) W hW
  have hj : ParamHol P (O.dom i) j := by
    constructor
    · have h : Continuous (fun z : P.Pts => z.val) := continuous_subtype_val
      exact h.subtype_mk (fun z => (j z).property)
    · intro t
      exact ⟨id,Eventually.of_forall (fun _ => differentiableAt_id),Eventually.of_forall fun _ => rfl⟩
  have H (t : P.Pts) : j t ∈ W := by
    obtain ⟨v,hv,e⟩ := t.property
    exact (show j t = v from Subtype.ext e.symm).symm ▸ hv
  choose u eu using (show ∀ t : P.Pts, ∃ v, inclusion F₀ (J δ) c K k v = O.w i (j t)
    from H)
  have ep : u p = x := hi ((eu p).trans hx)
  have hu : smoothPlots F₀ (J δ) c K k T P u := by
    have he : (fun t => inclusion F₀ (J δ) c K k (u t)) = O.w i ∘ j := funext eu
    change Saturated (families F₀ (J δ) c K k T) P
      (fun t => inclusion F₀ (J δ) c K k (u t))
    rw [he]
    exact Descent.stable (families F₀ (J δ) c K k T) (O.dom i) P (O.w i) j hw hj
  let v : P.Pts → Marked.Total J c K k := fun t => scaleTotal J c K k ha ⟨δ,u t⟩
  have hv : totalPlots J c K k T P v := by
    refine (scaled_total ha J c K k T).1 P (fun t => ⟨δ,u t⟩) ?_
    apply sumPlots.mk _ hu
    intro D Q u₀ i₀ hu₀ hi₀
    exact Descent.stable (families F₀ (J δ) c K k T) D Q
      (fun t => inclusion F₀ (J δ) c K k (u₀ t)) i₀ hu₀ hi₀
  have hvp : chartPoint B b = (character J c K k χ (v p)).val := by
    unfold v
    rw [ep]
    exact hc
  obtain ⟨w,hw₀,dw,ew⟩ := product_on_plot J c K k χ T hχ hP p v
    (Descent.family_map (total_stable J c K k T) _ _ hv) hvp
  obtain ⟨e₀,df,ef⟩ := fiber_inv g w hw₀ dw
  refine ⟨g.inv ∘ w,e₀,df,?_⟩
  change ∀ᶠ z in 𝓝 p.val, _
  filter_upwards [ew,ef] with z hz hz'
  intro y hy
  obtain ⟨t,r,et,er,hr⟩ := hz
  have ht : u t = y := hi ((eu t).trans ((congrArg (O.label i) et).trans hy))
  have hrv : (chartPoint B r).val.1 = s := by
    rw [hr]
    exact (character J c K k χ (v t)).property
  refine (hz' r er hrv).trans ?_
  have eh : (⟨chartPoint B r,hrv⟩ : FiberSpace L (curveCoordinates A) s) =
      character J c K k χ (v t) := Subtype.ext hr
  rw [eh]
  unfold v
  rw [ht]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Universal
end
