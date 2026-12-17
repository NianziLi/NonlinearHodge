import ComplexFiberBundle.Geometry.HodgeVariation.TranslatedFieldFormula

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure.HiggsTangentQuadraticDifferential
open NzLean.VariationNonabelianHodgeStructure.GlobalBeltramiPairing
open ComplexFiberBundle.Geometry.HodgeVariation.RotateSemiharmonicLift
open ComplexFiberBundle.Geometry.HodgeVariation.JointDolbeault

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open TensorJet FramedJet BundleTypes

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {P E S G ι κ η Z : Type*}
    [TopologicalSpace P] [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {A : Atlas P E S G ι}
    {H : Charts G Z η} {e : η} {u : FixedTensor ι E Z}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}
    {j : CurveAtlas S κ} [IsTopologicalGroup G]

namespace Marked.FramedAtlas
variable (U : FramedAtlas A j H u) (pr : Principal A D H)
    (h : FrameAtlas.Compatible A (U.chartFamily pr))

variable [FiniteDimensional ℂ Z] (hc : ComplexSemisimple H e)

/-- Smoothness in all complex linear functionals is sufficient on the
finite-dimensional Lie algebra. -/
private theorem smooth_functionals {f : ℂ → Z} {z : ℂ}
    (hs : ∀ l : Z →ₗ[ℂ] ℂ, ContDiffAt ℝ ∞ (fun w => l (f w)) z) :
    ContDiffAt ℝ ∞ f z := by
  let b := Module.finBasis ℂ Z
  have eq : f = fun w => ∑ a, b.coord a (f w) • b a := by
    funext w
    exact (b.sum_repr (f w)).symm
  rw [eq]
  exact ContDiffAt.sum fun a _ => (hs (b.coord a)).smul contDiffAt_const

include hc in
private theorem extended_natural (W : TangentField j) (r : κ → ℂ → Z)
    (law : ∀ i k x, x ∈ (j.e i).source → x ∈ (j.e k).source →
      r i (j.e i x) = adjointAt H e (U.ratio pr i (U.sectionAt k x)) (r k (j.e k x)) +
        W.v i (j.e i x) • U.principalDelta pr e i k x)
    (a b : κ × η × G) (p : P) (ha : p ∈ ((U.frameAtlas pr h).c a).source)
    (hb : p ∈ ((U.frameAtlas pr h).c b).source) :
    let B := U.frameAtlas pr h
    let X := extended H e W.v r
    B.carry a b p (X a (B.c a p)) = X b (B.c b p) := by
  rcases a with ⟨k,s,m⟩
  rcases b with ⟨i,t,l⟩
  intro B X
  have hk : A.π p ∈ (j.e k).source := ha.1
  have hi : A.π p ∈ (j.e i).source := hb.1
  have hck := U.centered_mem pr h hc k p hk
  have hci := U.centered_mem pr h hc i p hi
  have transport : B.carry (U.centered pr e k p) (U.centered pr e i p) p
      (W.v k (j.e k (A.π p)), r k (j.e k (A.π p))) =
      (W.v i (j.e i (A.π p)), r i (j.e i (A.π p))) := by
    have hv := U.centered_carry pr h hc i k p hi hk
      (W.v k (j.e k (A.π p))) (r k (j.e k (A.π p)))
    simpa only [W.law k i _ hk hi,← law i k _ hi hk] using hv
  exact (congrArg (B.carry (k,s,m) (i,t,l) p)
    (U.carry_to_chart pr h hc W.v r k s m p ha).symm).trans
      ((B.carry_comp hck ha hb _).trans
        ((B.carry_comp hck hci hb _).symm.trans (by
          rw [transport]
          exact U.carry_to_chart pr h hc W.v r i t l p hb)))

include U pr h hc in
private theorem extended_value (w : κ → ℂ → ℂ) (r : κ → ℂ → Z)
    (i : κ) (z : ℂ) (hz : z ∈ (j.e i).target) :
    extended H e w r (i,e,1) (axis H e z) = (w i z,r i z) := by
  let x := (j.e i).symm z
  let p := U.sectionAt i x
  have hx : x ∈ (j.e i).source := (j.e i).map_target hz
  have hp : p ∈ ((U.frameAtlas pr h).c (i,e,1)).source := by
    have h' := U.unit_mem pr h hx hc.identityChart
    rw [pr.unit] at h'
    exact h'
  have hq : U.centered pr e i p = (i,e,1) := by
    unfold centered
    rw [U.ratio_eq pr hx (pr.unit _).symm]
  have ht : j.e i (A.π p) = z := (congrArg (j.e i) (U.projects i x hx)).trans
    ((j.e i).right_inv hz)
  have h0 := U.centered_coord pr h e i p
  rw [hq,ht] at h0
  have hv := U.carry_to_chart pr h hc w r i e 1 p hp
  rw [hq,ht,h0,Atlas.carry_self _ hp] at hv
  exact hv.symm

/-- Realization of a base vector field and its affine frame term by a
smooth equivariant field on the translated principal atlas. -/
theorem realize_field :
    letI := hc.chartRing
    letI := hc.chartAlgebra
    ∀ (W : TangentField j) (r : FrameTerm (U.asJet pr hc) (fieldSymbol W)),
      ∃ X : fields (U.frameAtlas pr h), ∀ i z, z ∈ (j.e i).target →
        (U.jetCoordinates pr h hc).field X.val i z = (W.v i z,r.val i z) := by
  let _ := hc.chartRing
  let _ := hc.chartAlgebra
  intro W r
  let X := extended H e W.v r.val
  have law (i k x) (hi : x ∈ (j.e i).source) (hk : x ∈ (j.e k).source) :
      r.val i (j.e i x) =
        adjointAt H e (U.ratio pr i (U.sectionAt k x)) (r.val k (j.e k x)) +
        W.v i (j.e i x) • U.principalDelta pr e i k x := by
    have hr := r.law i k x hi hk
    rw [one_smul] at hr
    exact hr
  have hX : Field (U.frameAtlas pr h) X := by
    refine ⟨U.extended_smooth pr h hc W r.val (fun i z hz =>
      smooth_functionals (r.smooth i z hz)),?_,fun _ _ _ _ => rfl⟩
    intro a b y hy hp
    let B := U.frameAtlas pr h
    have hv := U.extended_natural pr h hc W r.val law a b _ ((B.c a).map_target hy) hp
    change B.carry a b ((B.c a).symm y) (X a (B.c a ((B.c a).symm y))) =
      X b (B.c b ((B.c a).symm y)) at hv
    rw [Atlas.carry,(B.c a).right_inv hy] at hv
    exact hv
  exact ⟨⟨X,hX⟩,fun i z hz => U.extended_value pr h hc W.v r.val i z hz⟩

end Marked.FramedAtlas

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
