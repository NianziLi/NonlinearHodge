import ComplexFiberBundle.Geometry.HodgeVariation.MarkedHiggsStability
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.ZPow

noncomputable section
open Set Filter
open scoped Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {V E X G Z ι κ κ' η : Type*} [TopologicalSpace V] [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

namespace CurveReplacement

/-- A coordinate change between the two atlases, viewed in its source coordinate. -/
def Compatible (c : κ → OpenPartialHomeomorph X ℂ)
    (d : κ' → OpenPartialHomeomorph X ℂ) : Prop :=
  ∀ i j z, z ∈ (c i).target → (c i).symm z ∈ (d j).source →
    DifferentiableAt ℂ ((d j) ∘ (c i).symm) z

variable {c : κ → OpenPartialHomeomorph X ℂ} {d : κ' → OpenPartialHomeomorph X ℂ}
    {A : Atlas V E X G ι} {H : Charts G Z η} {e : η}
    {J : ι → E → E →L[ℝ] E} {Φ : ι → E → E →L[ℝ] Z}

/-- The inverse chart identity makes the change of local coordinate
vanish to order exactly one after subtracting its value at the center. -/
theorem regular (hcd : Compatible c d) (hdc : Compatible d c)
    (i : κ) (j : κ') (x : ℂ) (hx : x ∈ (d j).target)
    (hi : (d j).symm x ∈ (c i).source) :
    let f := (c i) ∘ (d j).symm
    deriv f x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ (d j).target ∧
      (c i).symm (f y) = (d j).symm y ∧ DifferentiableAt ℂ f y := by
  intro f
  let g := (d j) ∘ (c i).symm
  have h₁ : ∀ᶠ y in 𝓝 x, (d j).symm y ∈ (c i).source :=
    ((d j).symm.continuousAt hx).eventually ((c i).open_source.mem_nhds hi)
  have h₂ := (d j).open_target.eventually_mem hx
  have he : ∀ᶠ y in 𝓝 x, (c i).symm (f y) = (d j).symm y :=
    h₁.mono fun y hy => (c i).left_inv hy
  have hgf : g ∘ f =ᶠ[𝓝 x] id := by
    filter_upwards [he,h₂] with y ey hy
    exact (congrArg (d j) ey).trans ((d j).right_inv hy)
  have dh : DifferentiableAt ℂ g (f x) := hcd i j _ ((c i).map_source hi)
    (he.self_of_nhds.symm ▸ (d j).map_target hx)
  have df : DifferentiableAt ℂ f x := hdc j i _ hx hi
  have h : deriv g (f x) * deriv f x = 1 :=
    (dh.hasDerivAt.comp x df.hasDerivAt).unique
      ((hasDerivAt_id' x).congr_of_eventuallyEq hgf)
  refine ⟨fun hzero => one_ne_zero (h.symm.trans (by rw [hzero,mul_zero])),?_⟩
  filter_upwards [h₂,h₁,he] with y hy hiy hey
  exact ⟨hy,hey,hdc j i y hy hiy⟩

omit [Group G] [TopologicalSpace G] in
theorem projection (hc : ∀ x, ∃ i, x ∈ (c i).source)
    (hcd : Compatible c d) (hdc : Compatible d c)
    (p : projectsHolomorphically A c J) : projectsHolomorphically A d J := by
  intro a j x hx hj π
  let u := fun z => A.π ((A.c a).symm z)
  obtain ⟨i,hi⟩ := hc (u x)
  let f := (d j) ∘ (c i).symm
  let v := (c i) ∘ u
  let w := (d j) ∘ u
  have hm : v x ∈ (c i).target := (c i).map_source hi
  have he : (c i).symm (v x) = u x := (c i).left_inv hi
  have hsrc : (c i).symm (v x) ∈ (d j).source := he.symm ▸ hj
  have df : DifferentiableAt ℂ f (v x) := hcd _ _ _ hm hsrc
  have hn : deriv f (v x) ≠ 0 := (regular hdc hcd j i (v x) hm hsrc).1
  have cg : ContinuousAt u x := A.cπ.continuousAt.comp ((A.c a).symm.continuousAt hx)
  have hg : w =ᶠ[𝓝 x] f ∘ v := by
    filter_upwards [cg.eventually ((c i).open_source.mem_nhds hi)] with y hy
    exact congrArg (d j) ((c i).left_inv hy).symm
  obtain ⟨dv,sv,lv⟩ := p a i x hx hi
  have dr : HasFDerivAt w (((fderiv ℂ f (v x)).restrictScalars ℝ).comp
      (fderiv ℝ v x)) x :=
    ((df.hasFDerivAt.restrictScalars ℝ).comp (f := v) x dv.hasFDerivAt).congr_of_eventuallyEq hg
  have act (y : E) : fderiv ℝ w x y = deriv f (v x) * fderiv ℝ v x y := by
    rw [dr.fderiv]
    exact fderiv_eq_deriv_mul
  refine ⟨dr.differentiableAt,?_,?_⟩
  · intro b
    obtain ⟨a',ha'⟩ := sv (b / deriv f (v x))
    have hv : fderiv ℝ v x a' = b / deriv f (v x) := ha'
    exact ⟨a',(act a').trans (by rw [hv,mul_comm,div_mul_cancel₀ _ hn])⟩
  · intro y
    have hl : fderiv ℝ v x (J a x y) = Complex.I * fderiv ℝ v x y := lv y
    change fderiv ℝ w x (J a x y) = Complex.I * fderiv ℝ w x y
    rw [act,act,hl,mul_left_comm]

omit [TopologicalSpace G] in
theorem section_change {L : Subgroup G} {R : Set V}
    (hcd : Compatible c d) (hdc : Compatible d c)
    (i : κ) (j : κ') (x : ℂ) (hx : x ∈ (d j).target)
    (hi : (d j).symm x ∈ (c i).source)
    {U : Set ℂ} (ho : IsOpen U) (hu : c i ((d j).symm x) ∈ U)
    {σ : ℂ → V} (hσ : ReductionSection A (c i) J L R U σ)
    {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    let f := (c i) ∘ (d j).symm
    ∃ W : Set ℂ, IsOpen W ∧ x ∈ W ∧ ReductionSection A (d j) J L R W (σ ∘ f) ∧
      ∀ z ∈ W, f z ∈ U ∧ DifferentiableAt ℂ f z ∧ P z := by
  intro f
  have hf : DifferentiableAt ℂ f x := hdc j i _ hx hi
  have hs := (regular hcd hdc i j x hx hi).2
  have hU : ∀ᶠ z in 𝓝 x, f z ∈ U := hf.continuousAt.eventually (ho.mem_nhds hu)
  obtain ⟨W,hW,oW,hxW⟩ := _root_.mem_nhds_iff.mp (hs.and (hU.and hp))
  have hw (z : ℂ) (hz : z ∈ W) : f z ∈ U ∧ DifferentiableAt ℂ f z ∧ P z :=
    ⟨(hW hz).2.1,(hW hz).1.2.2,(hW hz).2.2⟩
  have cf : ContinuousOn f W := fun z hz => (hw z hz).2.1.continuousAt.continuousWithinAt
  refine ⟨W,oW,hxW,⟨fun _ hz => (hW hz).1.1,hσ.2.1.comp cf
    (fun z hz => (hw z hz).1),?_,?_⟩,hw⟩
  · intro z hz q
    have he : (c i).symm (f z) = (d j).symm z := (hW hz).1.2.1
    rw [← he]
    exact hσ.2.2.1 _ (hw z hz).1 q
  · intro z hz a ha
    obtain ⟨da,ja⟩ := hσ.2.2.2 _ (hw z hz).1 a ha
    have dh := da.hasFDerivAt.comp (f := f) z ((hw z hz).2.1.hasFDerivAt.restrictScalars ℝ)
    refine ⟨dh.differentiableAt,?_⟩
    intro v
    let s := (A.c a) ∘ σ
    change fderiv ℝ (s ∘ f) z (Complex.I * v) = J a (s (f z)) (fderiv ℝ (s ∘ f) z v)
    rw [dh.fderiv]
    change fderiv ℝ s (f z) (fderiv ℂ f z (Complex.I • v)) =
      J a (s (f z)) (fderiv ℝ s (f z) (fderiv ℂ f z v))
    rw [map_smul]
    exact ja _

theorem reduction (hc : ∀ x, ∃ i, x ∈ (c i).source)
    (hcd : Compatible c d) (hdc : Compatible d c)
    {L : Subgroup G} {R : Set V} (h : InvariantReduction A c H e J Φ L R) :
    InvariantReduction A d H e J Φ L R := by
  refine ⟨?_,h.2⟩
  intro j x hx
  obtain ⟨i,hi⟩ := hc ((d j).symm x)
  obtain ⟨U,σ,oU,hU,s⟩ := h.1 i _ ((c i).map_source hi)
  obtain ⟨W,oW,hW,hw,_⟩ := section_change hcd hdc i j x hx hi oU hU s
    (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  exact ⟨W,_,oW,hW,hw⟩

omit [TopologicalSpace G] in
/-- The same integer orders and the same equivariant function represent
the character divisor. The changed unit is the product of the old unit
with an integer power of the divided difference. -/
theorem divisor (hc : ∀ x, ∃ i, x ∈ (c i).source)
    (hcd : Compatible c d) (hdc : Compatible d c)
    {L : Subgroup G} {R : Set V} {χ : L →* Units ℂ}
    {n : X → ℤ} {a : V → ℂ} (h : CharacterDivisor A c J L R χ n a) :
    CharacterDivisor A d J L R χ n a := by
  refine ⟨h.1,?_⟩
  intro j x hx
  obtain ⟨i,hi⟩ := hc ((d j).symm x)
  let f := (c i) ∘ (d j).symm
  have hm : f x ∈ (c i).target := (c i).map_source hi
  have he : (c i).symm (f x) = (d j).symm x := (c i).left_inv hi
  obtain ⟨U,σ,b,oU,hU,s,db,nb,eb⟩ := h.2 i (f x) hm
  rw [he] at eb
  obtain ⟨hn,df⟩ := regular hcd hdc i j x hx hi
  have an : AnalyticAt ℂ f x := Complex.analyticAt_iff_eventually_differentiableAt.mpr
    (df.mono fun _ hz => hz.2.2)
  let t := dslope f x
  have nt : t x ≠ 0 := by simpa only [t,dslope_same] using hn
  have ht : ∀ᶠ y in 𝓝 x, t y ≠ 0 ∧ DifferentiableAt ℂ t y :=
    ((an.dslope x).continuousAt.eventually_ne nt).and
      ((an.dslope x).eventually_analyticAt.mono fun _ hz => hz.differentiableAt)
  obtain ⟨W,oW,hW,hw,hz⟩ := section_change hcd hdc i j x hx hi oU hU s ht
  let k := n ((d j).symm x)
  refine ⟨W,σ ∘ f,fun y => t y ^ k * b (f y),oW,hW,hw,?_,?_,?_⟩
  · intro y hy
    obtain ⟨hu,dy,ny,dt⟩ := hz y hy
    have hb : DifferentiableAt ℂ b (f y) := db.differentiableAt (oU.mem_nhds hu)
    exact ((dt.zpow (m := k) (Or.inl ny)).mul (hb.comp y dy)).differentiableWithinAt
  · intro y hy
    exact mul_ne_zero (zpow_ne_zero k (hz y hy).2.2.1) (nb _ (hz y hy).1)
  · intro y hy hxy
    have hs : (y - x) * t y = f y - f x := sub_smul_dslope f x y
    have hy' : f y ≠ f x ∨ k = 0 := hxy.imp_left fun hn =>
      sub_ne_zero.mp (hs ▸ mul_ne_zero (sub_ne_zero.mpr hn) (hz y hy).2.2.1)
    change a (σ (f y)) = (y - x) ^ k * (t y ^ k * b (f y))
    rw [eb _ (hz y hy).1 hy',← hs,mul_zpow,mul_assoc]

theorem stability (hc : ∀ x, ∃ i, x ∈ (c i).source)
    (hd : ∀ x, ∃ i, x ∈ (d i).source)
    (hcd : Compatible c d) (hdc : Compatible d c)
    (h : HiggsStable A c H e J Φ) : HiggsStable A d H e J Φ := by
  intro L M hL R hR
  obtain ⟨m,⟨χ,hχ,n,a,ht,ha⟩,hm⟩ := h L M hL R (reduction hd hdc hcd hR)
  exact ⟨m,⟨χ,hχ,n,a,ht,divisor hc hcd hdc ha⟩,hm⟩

end CurveReplacement

/-- Stability is unchanged under compatible replacements of the curve
coordinates, without changing the principal atlas or its tensors. -/
theorem stable_rechart (A : Atlas V E X G ι) (c : κ → OpenPartialHomeomorph X ℂ)
    (d : κ' → OpenPartialHomeomorph X ℂ) (H : Charts G Z η) (e : η)
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] (u : FixedTensor ι E Z)
    (hc : ∀ x, ∃ i, x ∈ (c i).source) (hd : ∀ x, ∃ i, x ∈ (d i).source)
    (hcd : ∀ i j z, z ∈ (c i).target → (c i).symm z ∈ (d j).source →
      DifferentiableAt ℂ ((d j) ∘ (c i).symm) z)
    (hdc : ∀ i j z, z ∈ (d i).target → (d i).symm z ∈ (c j).source →
      DifferentiableAt ℂ ((c j) ∘ (d i).symm) z) :
    stablePair A c H e F u ↔ stablePair A d H e F u := by
  constructor
  · rintro ⟨hp,hj,hs⟩
    exact ⟨hp,CurveReplacement.projection hc hcd hdc hj,
      CurveReplacement.stability hc hd hcd hdc hs⟩
  · rintro ⟨hp,hj,hs⟩
    exact ⟨hp,CurveReplacement.projection hd hdc hcd hj,
      CurveReplacement.stability hd hc hdc hcd hs⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
