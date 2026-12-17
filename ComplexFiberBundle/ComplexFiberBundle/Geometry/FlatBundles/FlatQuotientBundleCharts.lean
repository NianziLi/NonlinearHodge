import ComplexFiberBundle.Geometry.FlatBundles.DeckQuotientCoordinates

noncomputable section
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
open Set Filter Topology TopologicalSpace
open scoped Manifold
open NonlinearHodge NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Suspension
namespace NzLean.NonlinearHarmonicMetrics.FlatQuotientBundleCharts
universe u

section Principal

variable {B : ComplexManifold.{u}} {E Γ : Type u}
  [TopologicalSpace E] [Group Γ] [MulAction Γ E]
  {p : E → B.carrier} (d : CoverData Γ p)
  (H : ComplexManifold.{u}) [Group H.carrier] [MulAction Γ H.carrier]

/-- The right action is jointly holomorphic. Its expression in every
product chart is smooth of all orders. The unique transporter condition
states freeness and transitivity on each principal fiber. -/
def PrincipalRight (c : ChartedSpace (B.model × H.model) (Total Γ E H.carrier)) : Prop :=
  letI := c
  let π := project (Y := H.carrier) p d.preserve
  Function.Surjective π ∧
  ∃ R : Total Γ E H.carrier → H.carrier → Total Γ E H.carrier,
    (∀ (a : E) (g k : H.carrier),
      R (quotientMap (Γ := Γ) (a,g)) k = quotientMap (Γ := Γ) (a,g * k)) ∧
    (∀ q, R q 1 = q) ∧
    (∀ q k l, R (R q k) l = R q (k * l)) ∧
    (∀ q k, π (R q k) = π q) ∧
    (∀ q q', π q = π q' → ∃! k, R q k = q') ∧
    (∀ (σ : Sheet p) (s : B.carrier) (g k : H.carrier),
      R (frame d σ (s,g)) k = frame d σ (s,g * k)) ∧
    (∀ σ : Sheet p, ContMDiff ((pm B H).prod (cm H)) (pm B H) ⊤
      (fun x : (B.carrier × H.carrier) × H.carrier =>
        (frame d σ).symm (R (frame d σ x.1) x.2))) ∧
    MDifferentiable ((qm B H).prod (cm H)) (qm B H)
      (fun x : Total Γ E H.carrier × H.carrier => R x.1 x.2)

private theorem makePrincipal [ContinuousConstSMul Γ E]
    (hmul : ContMDiff (pm H H) (cm H) ⊤
      (fun x : H.carrier × H.carrier => x.1 * x.2))
    (comm : ∀ (a : Γ) (g k : H.carrier), (a • g) * k = a • (g * k))
    (c : ChartedSpace (B.model × H.model) (Total Γ E H.carrier))
    (charts : BundleCharts (B := B) d H c) : PrincipalRight (B := B) d H c := by
  letI := c
  let π := project (Y := H.carrier) p d.preserve
  let R : Total Γ E H.carrier → H.carrier → Total Γ E H.carrier :=
    fun q k => mapFiber (Γ := Γ) (E := E) (fun g : H.carrier => g * k)
      (fun a g => comm a g k) q
  have hr (a : E) (g k : H.carrier) :
      R (quotientMap (Γ := Γ) (a,g)) k = quotientMap (Γ := Γ) (a,g * k) := rfl
  have he (σ : Sheet p) (s : B.carrier) (g k : H.carrier) :
      R (frame d σ (s,g)) k = frame d σ (s,g * k) :=
    hr (anchor d σ s) g k
  have hc (σ : Sheet p) (q : Total Γ E H.carrier) (k : H.carrier) :
      R q k = frame d σ (((frame d σ).symm q).1,((frame d σ).symm q).2 * k) := by
    let F := frame (Z := H.carrier) d σ
    exact (congrArg (fun w => R w k) (F.apply_symm_apply q).symm).trans
      (he σ (F.symm q).1 (F.symm q).2 k)
  let m : (B.carrier × H.carrier) × H.carrier → B.carrier × H.carrier :=
    fun x => (x.1.1,x.1.2 * x.2)
  have hm : ContMDiff ((pm B H).prod (cm H)) (pm B H) ⊤ m := by
    have h₁ : ContMDiff ((pm B H).prod (cm H)) (pm B H) ⊤
        (fun x : (B.carrier × H.carrier) × H.carrier => x.1) := contMDiff_fst
    have ha : ContMDiff (pm B H) (cm B) ⊤
        (fun y : B.carrier × H.carrier => y.1) := contMDiff_fst
    have hb : ContMDiff (pm B H) (cm H) ⊤
        (fun y : B.carrier × H.carrier => y.2) := contMDiff_snd
    have hk : ContMDiff ((pm B H).prod (cm H)) (cm H) ⊤
        (fun x : (B.carrier × H.carrier) × H.carrier => x.2) := contMDiff_snd
    exact (ha.comp h₁).prodMk (hmul.comp ((hb.comp h₁).prodMk hk))
  refine ⟨?_,R,hr,?_,?_,?_,?_,he,?_,?_⟩
  · intro s
    obtain ⟨a,ha⟩ := d.onto s
    exact ⟨quotientMap (Γ := Γ) (a,(1 : H.carrier)),ha⟩
  · intro q
    induction q using Quotient.inductionOn with
    | h v =>
      change quotientMap (Γ := Γ) (v.1,v.2 * 1) = quotientMap (Γ := Γ) v
      rw [mul_one]
  · intro q k l
    induction q using Quotient.inductionOn with
    | h v =>
      change quotientMap (Γ := Γ) (v.1,v.2 * k * l) =
        quotientMap (Γ := Γ) (v.1,v.2 * (k * l))
      rw [mul_assoc]
  · intro q k
    exact Quotient.inductionOn q (fun _ => rfl)
  · intro q q' hq
    obtain ⟨σ,_⟩ := hasSheet d (π q)
    let F := frame (Z := H.carrier) d σ
    let z := F.symm q
    let w := F.symm q'
    have hb : z.1 = w.1 :=
      (coord_project d σ q).trans (hq.trans (coord_project d σ q').symm)
    refine ⟨z.2⁻¹ * w.2,?_,?_⟩
    · have hu : (z.1,z.2 * (z.2⁻¹ * w.2)) = w := by
        refine Prod.ext hb ?_
        change z.2 * (z.2⁻¹ * w.2) = w.2
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      exact (hc σ q (z.2⁻¹ * w.2)).trans
        ((congrArg F hu).trans (F.apply_symm_apply q'))
    · intro k hk
      have hl : (z.1,z.2 * k) = w := by
        apply F.injective
        exact (hc σ q k).symm.trans (hk.trans (F.apply_symm_apply q').symm)
      have hv : z.2 * k = w.2 := congrArg Prod.snd hl
      calc
        k = z.2⁻¹ * (z.2 * k) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = z.2⁻¹ * w.2 := by rw [hv]
  · intro σ
    let F := frame (Z := H.carrier) d σ
    have hco : (fun x : (B.carrier × H.carrier) × H.carrier =>
        F.symm (R (F x.1) x.2)) = m := by
      funext x
      exact (congrArg F.symm (he σ x.1.1 x.1.2 x.2)).trans
        (F.symm_apply_apply (x.1.1,x.1.2 * x.2))
    change ContMDiff ((pm B H).prod (cm H)) (pm B H) ⊤
      (fun x : (B.carrier × H.carrier) × H.carrier => F.symm (R (F x.1) x.2))
    rw [hco]
    exact hm
  · intro x
    obtain ⟨σ,hs⟩ := hasSheet d (π x.1)
    obtain ⟨_,_,_,_,hcharts,_⟩ := charts
    have hchart := (hcharts σ).2
    let F := frame (Z := H.carrier) d σ
    let f : Total Γ E H.carrier × H.carrier →
        (B.carrier × H.carrier) × H.carrier := fun y => (F.symm y.1,y.2)
    have hq : ContMDiffAt ((qm B H).prod (cm H)) (qm B H) ⊤
        (fun y : Total Γ E H.carrier × H.carrier => y.1) x := contMDiff_fst x
    have hk : ContMDiffAt ((qm B H).prod (cm H)) (cm H) ⊤
        (fun y : Total Γ E H.carrier × H.carrier => y.2) x := contMDiff_snd x
    have hf : MDifferentiableAt ((qm B H).prod (cm H))
        ((pm B H).prod (cm H)) f x :=
      ((hchart.2 x.1 hs).comp x (hq.mdifferentiableAt (by simp))).prodMk
        (hk.mdifferentiableAt (by simp))
    have hcomp : MDifferentiableAt ((qm B H).prod (cm H)) (pm B H) (m ∘ f) x :=
      ((hm (f x)).mdifferentiableAt (by simp)).comp x hf
    have hdom : (m (f x)).1 ∈ σ.domain := by
      change ((frame d σ).symm x.1).1 ∈ σ.domain
      rw [coord_project d σ]
      exact hs
    have hR : (fun y : Total Γ E H.carrier × H.carrier => R y.1 y.2) =
        F ∘ (m ∘ f) := funext fun y => hc σ y.1 y.2
    rw [hR]
    exact (hchart.1 (m (f x)) hdom).comp x hcomp

end Principal

/-- Principal and fiber bundle charts induced by universal covering
sections. The Lie group hypotheses are spelled out as holomorphic
multiplication and inversion. The deck group is the fundamental group
at the specified base point. Both actions on the typical fibers are
obtained by restriction along the given representation.

The imported suspension atlas uses the quotient topology. The separatedness
and countability proofs for that atlas apply to this same total space.
The finite subcover assertion records compactness of the base.
The lifted complex structure is compatible with the holomorphic covering
projection. The chart comparison itself only needs the covering topology. -/
theorem inducedCharts
    (B A H Y : ComplexManifold.{u})
    [ConnectedSpace B.carrier] [CompactSpace B.carrier]
    (s₀ : B.carrier) [SimplyConnectedSpace A.carrier]
    (p : A.carrier → B.carrier)
    [MulAction (FundamentalGroup B.carrier s₀) A.carrier]
    [ContinuousConstSMul (FundamentalGroup B.carrier s₀) A.carrier]
    (d : CoverData (FundamentalGroup B.carrier s₀) p)
    (_lifted : ContMDiff (cm A) (cm B) ⊤ p)
    [Group H.carrier] [ConnectedSpace H.carrier]
    (hmul : ContMDiff (pm H H) (cm H) ⊤
      (fun x : H.carrier × H.carrier => x.1 * x.2))
    (_hinv : ContMDiff (cm H) (cm H) ⊤ (fun g : H.carrier => g⁻¹))
    [MulAction H.carrier Y.carrier]
    (_faithful : ∀ g k : H.carrier, (∀ y : Y.carrier, g • y = k • y) → g = k)
    (hact : ContMDiff (pm H Y) (cm Y) ⊤
      (fun x : H.carrier × Y.carrier => x.1 • x.2))
    (ρ : FundamentalGroup B.carrier s₀ →* H.carrier) :
    letI : MulAction (FundamentalGroup B.carrier s₀) H.carrier :=
      MulAction.compHom H.carrier ρ
    letI : MulAction (FundamentalGroup B.carrier s₀) Y.carrier :=
      MulAction.compHom Y.carrier ρ
    DeckFacts d ∧
    RepresentationFormulas d ρ Y.carrier ∧
    RepresentationFormulas d ρ H.carrier ∧
    (∃ c : ChartedSpace (B.model × Y.model)
        (Total (FundamentalGroup B.carrier s₀) A.carrier Y.carrier),
      BundleCharts (B := B) d Y c) ∧
    ∃ c : ChartedSpace (B.model × H.model)
        (Total (FundamentalGroup B.carrier s₀) A.carrier H.carrier),
      BundleCharts (B := B) d H c ∧ PrincipalRight (B := B) d H c := by
  letI : MulAction (FundamentalGroup B.carrier s₀) H.carrier :=
    MulAction.compHom H.carrier ρ
  letI : MulAction (FundamentalGroup B.carrier s₀) Y.carrier :=
    MulAction.compHom Y.carrier ρ
  have hY : ∀ a : FundamentalGroup B.carrier s₀,
      ContMDiff (cm Y) (cm Y) ⊤ (fun y : Y.carrier => a • y) := by
    intro a
    have hc : ContMDiff (cm Y) (cm H) ⊤ (fun _ : Y.carrier => ρ a) :=
      contMDiff_const
    exact hact.comp (hc.prodMk contMDiff_id)
  have hH : ∀ a : FundamentalGroup B.carrier s₀,
      ContMDiff (cm H) (cm H) ⊤ (fun g : H.carrier => a • g) := by
    intro a
    have hc : ContMDiff (cm H) (cm H) ⊤ (fun _ : H.carrier => ρ a) :=
      contMDiff_const
    exact hmul.comp (hc.prodMk contMDiff_id)
  have comm : ∀ (a : FundamentalGroup B.carrier s₀) (g k : H.carrier),
      (a • g) * k = a • (g * k) := fun a g k => mul_assoc (ρ a) g k
  obtain ⟨c,hc⟩ := bundleExists (B := B) d H hH
  exact ⟨deckFacts d, representationFormulas d ρ Y.carrier,
    representationFormulas d ρ H.carrier, bundleExists (B := B) d Y hY,
    c,hc,makePrincipal (B := B) d H hmul comm c hc⟩

end NzLean.NonlinearHarmonicMetrics.FlatQuotientBundleCharts

end
