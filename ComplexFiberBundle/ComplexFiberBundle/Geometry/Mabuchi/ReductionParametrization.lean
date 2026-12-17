import ComplexFiberBundle.Geometry.KahlerFibrations.PrincipalAxes

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {P E T : Type} [TopologicalSpace P] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace E P] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A local smooth parametrization of a subset. The inverse chart has an
ambient smooth extension. Only the germs of the two maps are prescribed. -/
def Parametrized (E T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E P] [NormedAddCommGroup T] [NormedSpace ℝ T] (R : Set P) : Prop :=
  ∀ x : R, ∃ (f : P → T) (g : T → P),
    (∀ᶠ r : R in 𝓝 x, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f r.val ∧ g (f r.val) = r.val) ∧
    ∀ᶠ z in 𝓝 (f x.val), ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ g z ∧ g z ∈ R ∧ f (g z) = z

namespace Parametrized

variable {R : Set P}

private theorem open_chart (h : Parametrized E T R) (x : R) :
    ∃ (c : OpenPartialHomeomorph R T) (f : P → T), x ∈ c.source ∧
      (∀ r ∈ c.source, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ f r.val ∧ c r = f r.val) ∧
      ∀ t ∈ c.target, ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ (Subtype.val ∘ c.symm) t := by
  classical
  obtain ⟨f,g,hf,hg⟩ := h x
  let a : R → T := fun r => f r.val
  let b : T → R := fun z => if h : g z ∈ R then ⟨g z,h⟩ else x
  obtain ⟨U,hu,ou,hx⟩ := mem_nhds_iff.mp hf
  obtain ⟨V,hv,ov,hy⟩ := mem_nhds_iff.mp hg
  have co (r : R) (hr : r ∈ U) : ContinuousAt a r :=
    (hu hr).1.continuousAt.comp continuous_subtype_val.continuousAt
  have hb (t : T) (ht : t ∈ V) : (b t).val = g t := by
    simp only [b,dite_eq_left (hv ht).2.1]
  have sm (t : T) (ht : t ∈ V) :
      ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ (Subtype.val ∘ b) t := by
    apply (hv ht).1.congr_of_eventuallyEq
    filter_upwards [ov.eventually_mem ht] with y hy'
    exact hb y hy'
  have ci (t : T) (ht : t ∈ V) : ContinuousAt b t :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (sm t ht).continuousAt
  let c : OpenPartialHomeomorph R T := {
    toFun := a
    invFun := b
    source := U ∩ a ⁻¹' V
    target := V ∩ b ⁻¹' U
    map_source' := by
      intro r hr
      have e : b (a r) = r := Subtype.ext ((hb _ hr.2).trans (hu hr.1).2)
      exact ⟨hr.2,show b (a r) ∈ U from e.symm ▸ hr.1⟩
    map_target' := by
      intro t ht
      have e : a (b t) = t := (congrArg f (hb _ ht.1)).trans (hv ht.1).2.2
      exact ⟨ht.2,show a (b t) ∈ V from e.symm ▸ ht.1⟩
    left_inv' := fun r hr => Subtype.ext ((hb _ hr.2).trans (hu hr.1).2)
    right_inv' := fun t ht => (congrArg f (hb _ ht.1)).trans (hv ht.1).2.2
    continuousOn_toFun := fun r hr => (co r hr.1).continuousWithinAt
    continuousOn_invFun := fun t ht => (ci t ht.1).continuousWithinAt
    open_source := isOpen_iff_mem_nhds.mpr fun r hr =>
      inter_mem (ou.mem_nhds hr.1) ((co r hr.1).preimage_mem_nhds (ov.mem_nhds hr.2))
    open_target := isOpen_iff_mem_nhds.mpr fun t ht =>
      inter_mem (ov.mem_nhds ht.1) ((ci t ht.1).preimage_mem_nhds (ou.mem_nhds ht.2)) }
  exact ⟨c,f,⟨hx,hy⟩,fun _ hr => ⟨(hu hr.1).1,rfl⟩,fun t ht => sm t ht.1⟩

/-- The subset manifold has injective tangent inclusion and its smooth
maps are exactly the maps that are smooth in the ambient manifold. -/
structure Realizes (E T : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E P] [NormedAddCommGroup T] [NormedSpace ℝ T] (R : Set P)
    [ChartedSpace T R] : Prop where
  manifold : IsManifold 𝓘(ℝ,T) ∞ R
  smooth : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ (Subtype.val : R → P)
  immersion : ∀ x : R, Function.Injective (tangentD ℝ T E (Subtype.val : R → P) x)
  lift : ∀ {B J N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [TopologicalSpace J]
    [TopologicalSpace N] [ChartedSpace J N] {I : ModelWithCorners ℝ B J}
    {f : N → R} {x : N}, ContMDiffAt I 𝓘(ℝ,E) ∞ (Subtype.val ∘ f) x → ContMDiffAt I 𝓘(ℝ,T) ∞ f x

theorem realize (h : Parametrized E T R) :
    ∃ _c : ChartedSpace T R, Realizes E T R := by
  choose c f hm hf hg using h.open_chart
  let a : ChartedSpace T R := {
    atlas := Set.range c
    chartAt := c
    mem_chart_source := hm
    chart_mem_atlas := fun r => ⟨r,rfl⟩ }
  have hman : IsManifold 𝓘(ℝ,T) ∞ R := by
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨r,rfl⟩ ⟨s,rfl⟩ t ht
    have h₁ : t ∈ (c r).target := ht.1.1
    have h₂ : (c r).symm t ∈ (c s).source := ht.1.2
    have h₃ : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (c s ∘ (c r).symm) t := by
      apply ((hf s _ h₂).1.comp (f := Subtype.val ∘ (c r).symm) t (hg r _ h₁)).congr_of_eventuallyEq
      filter_upwards [((c r).symm.continuousAt h₁).eventually
        ((c s).open_source.eventually_mem h₂)] with y hy
      exact (hf s _ hy).2
    exact (contMDiffAt_iff_contDiffAt.mp h₃).contDiffWithinAt
  have hinc : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ (Subtype.val : R → P) := by
    intro r
    apply contMDiffAt_iff_source.mpr
    exact (hg r _ ((c r).map_source (hm r))).contMDiffWithinAt
  refine ⟨a,hman,hinc,?_,?_⟩
  · intro r
    let π := (c r).symm ∘ f r
    have hc : ContMDiffAt 𝓘(ℝ,T) 𝓘(ℝ,T) ∞ (c r).symm (f r r.val) := by
      rw [← (hf r _ (hm r)).2]
      exact (contMDiffWithinAt_extChartAt_symm_range_self (I := 𝓘(ℝ,T)) (n := ∞) r).contMDiffAt
        (by simp [mfld_simps])
    have hd : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,T) ∞ π r.val := hc.comp r.val (hf r _ (hm r)).1
    have he : π ∘ Subtype.val =ᶠ[𝓝 r] (id : R → R) := by
      filter_upwards [(c r).open_source.eventually_mem (hm r)] with s hs
      change (c r).symm (f r s.val) = s
      rw [← (hf r s hs).2,(c r).left_inv hs]
    have hi : tangentD ℝ T T (π ∘ Subtype.val) r = tangentD ℝ T T (id : R → R) r :=
      he.mfderiv_eq (I := 𝓘(ℝ,T)) (I' := 𝓘(ℝ,T))
    have hh (w : T) : tangentD ℝ E T π r.val (tangentD ℝ T E (Subtype.val : R → P) r w) = w := by
      unfold tangentD at hi
      rw [mfderiv_comp r (hd.mdifferentiableAt (by simp))
        ((hinc r).mdifferentiableAt (by simp)),mfderiv_id] at hi
      exact DFunLike.congr_fun hi w
    intro u v eq
    exact (hh u).symm.trans ((congrArg (tangentD ℝ E T π r.val) eq).trans (hh v))
  · intro B J N _ _ _ _ _ I g x hx
    have hgc : ContinuousAt g x := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hx.continuousAt
    refine contMDiffAt_iff_target.mpr ⟨hgc,?_⟩
    apply ((hf (g x) _ (hm _)).1.comp (f := Subtype.val ∘ g) x hx).congr_of_eventuallyEq
    filter_upwards [hgc.eventually ((c (g x)).open_source.eventually_mem (hm _))] with y hy
    exact (hf (g x) _ hy).2

end Parametrized

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {A : PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier}
  {K : Subgroup H.carrier} {R : Set P.carrier}
  {D : Submodule ℝ H.model} [ChartedSpace D K]

/-- A local smooth left inverse to the inclusion of the subgroup. -/
def LocalRetractions (K : Subgroup H.carrier) (D : Submodule ℝ H.model)
    [ChartedSpace D K] : Prop :=
  ∀ k : K, ∃ ρ : H.carrier → K,
    (∀ᶠ h in 𝓝 (k : H.carrier), ContMDiffAt 𝓘(ℝ,H.model) 𝓘(ℝ,D) ∞ ρ h) ∧
    ∀ᶠ l : K in 𝓝 k, ρ (l : H.carrier) = l

/-- The two local coordinates in an ambient principal chart, adapted to
a section of the reduced set. -/
structure AdaptedAt
    (A : PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier)
    (K : Subgroup H.carrier) (R : Set P.carrier) (σ : S.carrier → P.carrier)
    (τ : P.carrier → H.carrier) (y : S.carrier) : Prop where
  smooth : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,P.model) ∞ σ y
  proj : A.proj (σ y) = y
  orbit : ∀ p, A.proj p = y → (p ∈ R ↔ ∃ k : K, A.act (σ y,k.val) = p)
  inv : ∀ g, τ (A.act (σ y,g)) = g
  point : ∀ p, A.proj p = y →
    ContMDiffAt 𝓘(ℝ,P.model) 𝓘(ℝ,H.model) ∞ τ p ∧ A.act (σ y,τ p) = p

def AdaptedFrames
    (A : PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier)
    (K : Subgroup H.carrier) (R : Set P.carrier) : Prop :=
  ∀ s, ∃ σ τ, ∀ᶠ y in 𝓝 s, AdaptedAt (S := S) (H := H) (P := P) A K R σ τ y

namespace AdaptedAt

variable {σ : S.carrier → P.carrier} {τ : P.carrier → H.carrier} {y : S.carrier}
  (h : AdaptedAt (S := S) (H := H) (P := P) A K R σ τ y)

include h

theorem mem : σ y ∈ R :=
  (h.orbit _ h.proj).mpr ⟨1,A.rightOne _⟩

theorem ratio (p : R) (hp : A.proj p.val = y) : τ p.val ∈ K := by
  obtain ⟨k,he⟩ := (h.orbit _ hp).mp p.property
  rw [← he,h.inv]
  exact k.property

theorem closed (p : R) (hp : A.proj p.val = y) (k : K) :
    A.act (p.val,k.val) ∈ R := by
  refine (h.orbit _ ((A.over _ _).trans hp)).mpr ?_
  obtain ⟨l,he⟩ := (h.orbit _ hp).mp p.property
  exact ⟨l*k,(A.rightMul (σ y) l.val k.val).symm.trans (by rw [he])⟩

theorem unique (p q : R) (hp : A.proj p.val = y) (hq : A.proj q.val = y) :
    ∃! k : K, A.act (p.val,k.val) = q.val := by
  obtain ⟨l,hl⟩ := (h.orbit _ hp).mp p.property
  obtain ⟨m,hm⟩ := (h.orbit _ hq).mp q.property
  have e : A.act (p.val,(l⁻¹ * m : K).val) = q.val := by
    change A.act (p.val,l.val⁻¹ * m.val) = q.val
    rw [← hl,A.rightMul,mul_inv_cancel_left,hm]
  exact ⟨_,e,fun k hk => Subtype.ext ((A.torsor _ _ (hp.trans hq.symm)).unique hk e)⟩

end AdaptedAt

namespace AdaptedFrames

open Classical in
def toGroup (K : Subgroup H.carrier) (g : H.carrier) : K :=
  if hg : g ∈ K then ⟨g,hg⟩ else 1

theorem toGroup_val {g : H.carrier} (hg : g ∈ K) :
    (toGroup (H := H) K g).val = g := by simp only [toGroup,dite_eq_left hg]

theorem coord_cont {X : Type} [TopologicalSpace X] {f : X → H.carrier} {x : X}
    (hf : ContinuousAt f x) (he : ∀ᶠ y in 𝓝 x, f y ∈ K) :
    ContinuousAt (toGroup (H := H) K ∘ f) x := by
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  exact hf.congr (he.mono fun _ hy => (toGroup_val (H := H) hy).symm)

theorem coord_smooth {B X : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [TopologicalSpace X] [ChartedSpace B X] {f : X → H.carrier} {x : X}
    (hret : LocalRetractions (H := H) K D) (hf : ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,H.model) ∞ f x)
    (he : ∀ᶠ y in 𝓝 x, f y ∈ K) :
    ContMDiffAt 𝓘(ℝ,B) 𝓘(ℝ,D) ∞ (toGroup (H := H) K ∘ f) x := by
  obtain ⟨ρ,hρ,hr⟩ := hret (toGroup (H := H) K (f x))
  rw [toGroup_val (H := H) he.self_of_nhds] at hρ
  apply (hρ.self_of_nhds.comp x hf).congr_of_eventuallyEq
  filter_upwards [(coord_cont (H := H) hf.continuousAt he).eventually hr,he] with y hy hm
  change ρ (toGroup (H := H) K (f y)).val = _ at hy
  rw [toGroup_val (H := H) hm] at hy
  exact hy.symm

end AdaptedFrames

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end

noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
open NonlinearHodge.PaperGeometry
open NzLean.RelativelyKahlerFibrations.Lemma426

namespace ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000

variable {S H P : ComplexManifold.{0}} [Group H.carrier]
  {A : PrincipalAtlas ℝ S.model H.model P.model S.carrier H.carrier P.carrier}
  {K : Subgroup H.carrier} {R : Set P.carrier}
  {D : Submodule ℝ H.model} [ChartedSpace D K]

namespace AdaptedFrames

/-- On an adapted section the base and subgroup charts give local
coordinates on the reduced space. The subgroup coordinate extends to
ambient points by a smooth local retraction. -/
theorem parametrized [IsManifold 𝓘(ℝ,D) ∞ K]
    (h : AdaptedFrames (S := S) (H := H) (P := P) A K R)
    (hk : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,H.model) ∞ K.subtype)
    (hret : LocalRetractions (H := H) K D) :
    Parametrized P.model (S.model × D) R := by
  let _ : IsManifold 𝓘(ℂ,S.model) 1 S.carrier := IsManifold.of_le (n := ω) (by simp)
  let _ : IsManifold 𝓘(ℝ,S.model) ∞ S.carrier := Submersion.underlyingRealManifold
  intro x
  let s := A.proj x.val
  obtain ⟨σ,τ,hσ⟩ := h s
  let k : K := ⟨τ x.val,hσ.self_of_nhds.ratio x rfl⟩
  obtain ⟨ρ,hρ,hr⟩ := hret k
  let a := chartAt S.model s
  let b := chartAt D k
  have ha : s ∈ a.source := mem_chart_source _ _
  have hb : k ∈ b.source := mem_chart_source _ _
  let f := fun p => (a (A.proj p), b (ρ (τ p)))
  let g := fun t : S.model × D => A.act (σ (a.symm t.1),(b.symm t.2).val)
  have e : ρ (τ x.val) = k := hr.self_of_nhds
  refine ⟨f,g,?_,?_⟩
  · have c₁ : ContinuousAt (A.proj ∘ (Subtype.val : R → P.carrier)) x :=
      (A.regularProj x.val).continuousAt.comp continuous_subtype_val.continuousAt
    have c₂ : ContinuousAt (τ ∘ (Subtype.val : R → P.carrier)) x :=
      (hσ.self_of_nhds.point _ rfl).1.continuousAt.comp continuous_subtype_val.continuousAt
    have c₃ : ContinuousAt (toGroup (H := H) K ∘ τ ∘ (Subtype.val : R → P.carrier)) x := by
      apply coord_cont (H := H) c₂
      filter_upwards [c₁.eventually hσ] with r t
      exact t.ratio _ rfl
    have ek : (toGroup (H := H) K ∘ τ ∘ (Subtype.val : R → P.carrier)) x = k :=
      Subtype.ext (toGroup_val (H := H) k.property)
    have c₄ := c₃.tendsto
    rw [ek] at c₄
    filter_upwards [c₁.eventually hσ,c₁.eventually (a.open_source.eventually_mem ha),
      c₂.eventually hρ,c₄.eventually hr,c₄.eventually (b.open_source.eventually_mem hb)]
      with r hy h₁ h₂ h₃ h₄
    have et : (ρ (τ r.val)).val = τ r.val := by
      change ρ (toGroup (H := H) K (τ r.val)).val = _ at h₃
      rw [toGroup_val (H := H) (hy.ratio _ rfl)] at h₃
      rw [h₃]
      exact toGroup_val (H := H) (hy.ratio _ rfl)
    have h₅ : ρ (τ r.val) ∈ b.source := by
      change ρ (toGroup (H := H) K (τ r.val)).val = _ at h₃
      rw [toGroup_val (H := H) (hy.ratio _ rfl)] at h₃
      rw [h₃]
      exact h₄
    constructor
    · apply (contMDiffAt_prod_module_iff f).mpr
      exact ⟨(contMDiffAt_of_mem_maximalAtlas
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,S.model)) s) h₁).comp (f := A.proj) r.val (A.regularProj _),
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,D)) k) h₅).comp (f := ρ ∘ τ) r.val
          (h₂.comp (f := τ) r.val (hy.point _ rfl).1)⟩
    · dsimp only [g,f]
      change A.proj r.val ∈ a.source at h₁
      rw [a.left_inv h₁,b.left_inv h₅,et]
      exact (hy.point _ rfl).2
  · rw [show f x.val = (a s,b k) by simp only [f,s,e]]
    have c₁ : ContinuousAt (fun t : S.model × D => a.symm t.1) (a s,b k) :=
      (a.symm.continuousAt (a.map_source ha)).comp (f := Prod.fst) continuousAt_fst
    have c₂ : ContinuousAt (fun t : S.model × D => b.symm t.2) (a s,b k) :=
      (b.symm.continuousAt (b.map_source hb)).comp (f := Prod.snd) continuousAt_snd
    have c₃ := c₁.tendsto
    have c₄ := c₂.tendsto
    dsimp only at c₃ c₄
    rw [a.left_inv ha] at c₃
    rw [b.left_inv hb] at c₄
    filter_upwards [c₃.eventually hσ,c₄.eventually hr,
      continuousAt_fst.eventually (a.open_target.eventually_mem (a.map_source ha)),
      continuousAt_snd.eventually (b.open_target.eventually_mem (b.map_source hb))]
      with t hy ht h₁ h₂
    have hproj : A.proj (g t) = a.symm t.1 := (A.over _ _).trans hy.proj
    refine ⟨?_,(hy.orbit _ hproj).mpr ⟨b.symm t.2,rfl⟩,?_⟩
    · have sa : ContMDiffAt 𝓘(ℝ,S.model) 𝓘(ℝ,S.model) ∞ a.symm t.1 :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas s) h₁
      have sb : ContMDiffAt 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ b.symm t.2 :=
        contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas k) h₂
      have sf : ContMDiffAt 𝓘(ℝ,S.model × D) 𝓘(ℝ,S.model) ∞ Prod.fst t :=
        contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
      have ss : ContMDiffAt 𝓘(ℝ,S.model × D) 𝓘(ℝ,D) ∞ Prod.snd t :=
        contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
      exact (A.regularAct _).comp t ((hy.smooth.comp t (sa.comp t sf)).prodMk
        ((hk _).comp t (sb.comp t ss)))
    · have eτ : τ (g t) = (b.symm t.2).val := hy.inv _
      dsimp only [f]
      rw [hproj,eτ,ht,a.right_inv h₁,b.right_inv h₂]

end AdaptedFrames

end ComplexFiberBundle.Geometry.KahlerFibrations.PolarizedFrames
end
