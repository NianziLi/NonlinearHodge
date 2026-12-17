import ComplexFiberBundle.Geometry.HodgeVariation.JointRealRepresentative

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
open TensorJet Marked BundleTypes ProductChart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P S E G ι α η κ : Type*} [TopologicalSpace P] [TopologicalSpace S]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B Z F : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {A : Atlas P E S G ι} {c : B → α → OpenPartialHomeomorph S ℂ}
    {H : Charts G Z η} {e : η}
    {D : Charts S (Fin 2 → ℝ) κ}
    {T : Parameter}
    {m : ℕ} {U : Set (Coord m)}
    {J : ι → Coord m × E → E →L[ℝ] E} {Φ : ι → Coord m × E → E →L[ℝ] Z}

variable [IsTopologicalGroup G] [FiniteDimensional ℂ Z] [CompleteSpace F]
    [FiniteDimensional ℝ E] [T2Space S] [CompactSpace S] [SecondCountableTopology S]
    [T2Space G] [SecondCountableTopology G] [T2Space P] [SecondCountableTopology P]
    (hg : ComplexSemisimple H e) (surface : Oriented D) (h : Principal A D H)
    (hT : IsOpen T.region) {q : T.Pts → Joint F A c H e}
    (hc : Marking T D (fun t => c (q t).1))
    (hs : ChartsJoint T D (fun t => c (q t).1))
    (hol : CurveHol T (fun t => c (q t).1))
    (L : α → Curve (Coord T.dim) D)
    (hl : Realizes (T := T) L (fun t => c (q t).1))
    (hq : Marked.represents (D := T) (X := fun _ => S) F (fun _ => A)
      (fun t => c (q t).1) H e (fun t => (q t).2.val))

include hg surface h hT hc hs hol hl hq

theorem classifying_open {W : Set (Joint F A c H e)} (hw : Open W) :
    IsOpen (q ⁻¹' W) := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  obtain ⟨U,hu,_,K,J,Φ,hlift,_⟩ := classifying_lift hg surface h hT hc hs hol L hl hq t
  have ho := hw T.dim U (q ∘ ret t) J Φ hlift
  have hm : t.val ∈ U ∩ (q ∘ ret t) ⁻¹' W :=
    ⟨hu,by rw [mem_preimage,Function.comp_apply,ret_val]; exact ht⟩
  have hval : ContinuousAt (fun s : T.Pts => s.val) t := continuous_subtype_val.continuousAt
  filter_upwards [hval.eventually (ho.eventually_mem hm)] with s hs'
  have hw' : q (ret t s.val) ∈ W := hs'.2
  rw [ret_val] at hw'
  exact hw'

/-- Pullback of the real quotient's first-order complex functions along
actual classifying families on open complex parameter domains. -/
theorem classifying_holomorphic :
    (∀ W : Set (Joint F A c H e), Open W → IsOpen (q ⁻¹' W)) ∧
    ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
      {W : Set (Joint F A c H e)} {f : Joint F A c H e → Y},
      ComplexFunction W f → ∀ t : T.Pts, q t ∈ W →
        DifferentiableAt ℂ (f ∘ q ∘ ret t) t.val := by
  refine ⟨fun _ hw => classifying_open hg surface h hT hc hs hol L hl hq hw,?_⟩
  intro Y _ _ W f hf t ht
  obtain ⟨U,hu,_,K,J,Φ,hlift,hpair⟩ := classifying_lift hg surface h hT hc hs hol L hl hq t
  have hw : (q ∘ ret t) t.val ∈ W := by rw [Function.comp_apply,ret_val]; exact ht
  exact hlift.differentiableAt hpair hf hu hw

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.JointReal
end
