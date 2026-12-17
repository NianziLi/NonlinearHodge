import ComplexFiberBundle.Geometry.HodgeVariation.GaugeHiggsHorizontal

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


/-- Smoothness of a local section tested after precomposition with
the projection of the smooth principal bundle. This avoids a choice
between the two induced atlases on a marked curve. -/
def SmoothAt (A : Atlas P E S G ι) (s : S → P) (x : S) : Prop :=
  ContinuousAt s x ∧ ∀ p, A.π p = x →
    ∃ i j, p ∈ (A.c i).source ∧ s x ∈ (A.c j).source ∧
      ContDiffAt ℝ ∞ (fun z => A.c j (s (A.π ((A.c i).symm z)))) (A.c i p)

omit [Group G] [TopologicalSpace G] in
theorem tensor.smoothAt (he : tensor A B u v e) (hi : tensor B A v u e.symm)
    (hp : ∀ p, B.π (e p) = A.π p) {s : S → P} {x : S}
    (hs : SmoothAt A s x) : SmoothAt B (e ∘ s) x := by
  refine ⟨e.continuous.continuousAt.comp hs.1,?_⟩
  intro q hq
  have hx : A.π (e.symm q) = x := by rw [← hp,e.apply_symm_apply,hq]
  obtain ⟨i,j,hi₁,hj₁,ds⟩ := hs.2 _ hx
  obtain ⟨a,ha⟩ := B.cover q
  obtain ⟨b,hb⟩ := B.cover (e (s x))
  refine ⟨a,b,ha,hb,?_⟩
  let f := fun z => A.c i (e.symm ((B.c a).symm z))
  let g := fun z => B.c b (e ((A.c j).symm z))
  let t := fun z => A.c j (s (A.π ((A.c i).symm z)))
  have hf : ContDiffAt ℝ ∞ f (B.c a q) :=
    (hi a i _ ((B.c a).map_source ha) (by rw [(B.c a).left_inv ha]; exact hi₁)).1
  have hg : ContDiffAt ℝ ∞ g (A.c j (s x)) :=
    (he j b _ ((A.c j).map_source hj₁) (by rw [(A.c j).left_inv hj₁]; exact hb)).1
  have et : f (B.c a q) = A.c i (e.symm q) := by simp only [f,(B.c a).left_inv ha]
  have ht : ContDiffAt ℝ ∞ t (f (B.c a q)) := et.symm ▸ ds
  have eg : (t ∘ f) (B.c a q) = A.c j (s x) := by
    simp only [Function.comp_apply,t,et,(A.c i).left_inv hi₁,hx]
  have hg' : ContDiffAt ℝ ∞ g ((t ∘ f) (B.c a q)) := eg.symm ▸ hg
  apply (hg'.comp _ (ht.comp _ hf)).congr_of_eventuallyEq
  have htend : Tendsto (B.c a).symm (𝓝 (B.c a q)) (𝓝 q) := by
    simpa only [(B.c a).left_inv ha] using ((B.c a).continuousAt_symm ((B.c a).map_source ha)).tendsto
  have h₁ := e.symm.continuous.continuousAt.tendsto.comp htend
  have h₂ : Tendsto (B.π ∘ (B.c a).symm) (𝓝 (B.c a q)) (𝓝 x) := by
    rw [← hq]
    exact B.cπ.continuousAt.tendsto.comp htend
  have h₃ := hs.1.tendsto.comp h₂
  filter_upwards [h₁.eventually ((A.c i).open_source.eventually_mem hi₁),
    h₃.eventually ((A.c j).open_source.eventually_mem hj₁)] with z hz hz'
  simp only [Function.comp_apply] at hz hz'
  simp only [Function.comp_apply,t,f,g,(A.c i).left_inv hz,← hp,e.apply_symm_apply,
    (A.c j).left_inv hz']

/-- A smooth compact-form reduction, specified by its right cosets. -/
def Reduction (A : Atlas P E S G ι) (K : Subgroup G) (R : Set P) : Prop :=
  ∀ x, ∃ s : S → P, ∀ᶠ y in 𝓝 x, A.π (s y) = y ∧ SmoothAt A s y ∧
    ∀ p, A.π p = y → (p ∈ R ↔ ∃ g ∈ K, A.R g (s y) = p)

omit [TopologicalSpace G] in
theorem tensor.reduction (he : tensor A B u v e) (hi : tensor B A v u e.symm)
    (hp : ∀ p, B.π (e p) = A.π p) (ha : ∀ p r, e (A.R r p) = B.R r (e p))
    {R : Set P} {T : Set Q} (hr : ∀ p, e p ∈ T ↔ p ∈ R) {K : Subgroup G}
    (h : Reduction A K R) : Reduction B K T := by
  intro x
  obtain ⟨s,hs⟩ := h x
  refine ⟨e ∘ s,?_⟩
  filter_upwards [hs] with y hy
  refine ⟨(hp _).trans hy.1,he.smoothAt hi hp hy.2.1,?_⟩
  intro q hq
  obtain ⟨p,rfl⟩ := e.surjective q
  rw [hr,hy.2.2 p ((hp p).symm.trans hq)]
  simp only [Function.comp_apply,← ha,e.injective.eq_iff]

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}


/-- A pointwise frame, no continuity imposed. This is exactly the
freedom of frame in the flat connection quotient. -/
structure Frame (A : Atlas P E S G ι) where
  value : S → P
  base : ∀ x, A.π (value x) = x
  one : ∀ x, A.R 1 (value x) = value x
  mul : ∀ x r t, A.R r (A.R t (value x)) = A.R (t*r) (value x)
  free : ∀ x, Function.Injective fun r => A.R r (value x)

variable {L : LieCharts G} {a b : Connection L S} {R : Set P} {T : Set Q}
    {H : Charts G Z η} {k : η} {adjoint : Z → Z} {K : Subgroup G}

omit [TopologicalSpace G] in
theorem Frame.fiber (F : Frame A) (x : S) (r : G) : A.π (A.R r (F.value x)) = x :=
  ((A.fibers (F.value x) _).mpr ⟨r,rfl⟩).symm.trans (F.base x)

/-- Local parallel sections describe the connection germ. In a
pointwise frame the germ through a point of coordinate r is the
section with pointwise coordinates a(x,y)r. -/
def Interprets (A : Atlas P E S G ι) (u : FixedTensor ι E Z) (R : Set P)
    (H : Charts G Z η) (k : η) (adjoint : Z → Z)
    (a : Connection L S) (F : Frame A) : Prop :=
  ∀ (s : S → P) (x : S) (r : G), s x = A.R r (F.value x) →
    (∀ᶠ y in 𝓝 x, A.π (s y) = y) →
    ((∀ᶠ y in 𝓝 x, FlatAt A u R H k adjoint s y) ↔
      ∀ᶠ y in 𝓝 x, s y = A.R (a.val x y * r) (F.value y))

/-- The flat connection associated to the Higgs tensor by a compact
reduction. The adjoint in reduction coordinates is fixed throughout. -/
def ReadsFlat (A : Atlas P E S G ι) (u : FixedTensor ι E Z)
    (H : Charts G Z η) (k : η) (adjoint : Z → Z) (K : Subgroup G)
    (a : Connection L S) : Prop :=
  ∃ R, Reduction A K R ∧ ∃ F, Interprets A u R H k adjoint a F

theorem Interprets.gauge {F D : Frame A}
    (ha : Interprets A u R H k adjoint a F) (hb : Interprets A u R H k adjoint b D) :
    Gauge L S a b := by
  have h (x : S) : ∃ r, A.R r (D.value x) = F.value x :=
    (A.fibers _ _).mp ((D.base x).trans (F.base x).symm)
  choose g hg using h
  refine ⟨g,?_⟩
  intro x
  let s := fun y => A.R (a.val x y) (F.value y)
  have hs : s x = F.value x := by simp only [s,a.property.1,F.one]
  have hp : ∀ᶠ y in 𝓝 x, A.π (s y) = y := Eventually.of_forall fun _ => F.fiber _ _
  have h₁ : ∀ᶠ y in 𝓝 x, FlatAt A u R H k adjoint s y :=
    (ha s x 1 (hs.trans (F.one x).symm) hp).mpr
      (Eventually.of_forall fun _ => by simp only [s,mul_one])
  have h₂ := (hb s x (g x) (hs.trans (hg x).symm) hp).mp h₁
  filter_upwards [h₂] with y hy
  apply D.free y
  dsimp only
  rw [← D.mul,hg]
  exact hy

theorem Interprets.flatClass {F D : Frame A}
    (ha : Interprets A u R H k adjoint a F) (hb : Interprets A u R H k adjoint b D) :
    (Quot.mk _ a : FlatClass L S) = Quot.mk _ b :=
  Quot.sound (ha.gauge hb)

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}

variable {L : LieCharts G} {a b : Connection L S} {R : Set P} {T : Set Q}
    {H : Charts G Z η} {k : η} {adjoint : Z → Z} {K : Subgroup G}

def Frame.push (F : Frame A) (e : P ≃ₜ Q) (hp : ∀ p, B.π (e p) = A.π p)
    (ha : ∀ p r, e (A.R r p) = B.R r (e p)) : Frame B where
  value x := e (F.value x)
  base x := (hp _).trans (F.base x)
  one x := by rw [← ha,F.one]
  mul x r t := by rw [← ha,← ha,← ha,F.mul]
  free x := by
    intro r t h
    apply F.free x
    apply e.injective
    simpa only [ha] using! h

theorem tensor.transport_reading (he : tensor A B u v e) (hi : tensor B A v u e.symm)
    (hp : ∀ p, B.π (e p) = A.π p) (ha : ∀ p r, e (A.R r p) = B.R r (e p))
    (hr : ∀ p, e p ∈ T ↔ p ∈ R) {F : Frame A}
    (h : Interprets A u R H k adjoint a F) :
    Interprets B v T H k adjoint a (F.push e hp ha) := by
  intro s x r hs hs'
  have epi (q : Q) : A.π (e.symm q) = B.π q := by rw [← hp,e.apply_symm_apply]
  have eR (q : Q) (r : G) : e.symm (B.R r q) = A.R r (e.symm q) := by
    apply e.injective
    rw [e.apply_symm_apply,ha,e.apply_symm_apply]
  have eT (q : Q) : e.symm q ∈ R ↔ q ∈ T := by rw [← hr,e.apply_symm_apply]
  have hx : (e.symm ∘ s) x = A.R r (F.value x) := by
    apply e.injective
    rw [Function.comp_apply,e.apply_symm_apply,ha]
    exact hs
  have hπ : ∀ᶠ y in 𝓝 x, A.π ((e.symm ∘ s) y) = y :=
    hs'.mono fun _ hy => (epi _).trans hy
  have h₁ := h _ _ _ hx hπ
  have eq : e ∘ (e.symm ∘ s) = s := funext fun y => e.apply_symm_apply _
  constructor
  · intro h₂
    have h₃ := h₁.mp (h₂.mono fun _ hy => hi.flatAt he epi eR eT hy)
    filter_upwards [h₃] with y hy
    have hd := congrArg e hy
    rw [Function.comp_apply,e.apply_symm_apply,ha] at hd
    exact hd
  · intro h₂
    have h₃ : ∀ᶠ y in 𝓝 x, (e.symm ∘ s) y = A.R (a.val x y * r) (F.value y) := by
      filter_upwards [h₂] with y hy
      apply e.injective
      rw [Function.comp_apply,e.apply_symm_apply,ha]
      exact hy
    have hd := (h₁.mpr h₃).mono fun _ hy => he.flatAt hi hp ha hr hy
    rw [eq] at hd
    exact hd

theorem tensor.same_flatClass (he : tensor A B u v e) (hi : tensor B A v u e.symm)
    (hp : ∀ p, B.π (e p) = A.π p) (ha : ∀ p r, e (A.R r p) = B.R r (e p))
    (hr : ∀ p, e p ∈ T ↔ p ∈ R) {F : Frame A} {D : Frame B}
    (h : Interprets A u R H k adjoint a F) (h' : Interprets B v T H k adjoint b D) :
    (Quot.mk _ a : FlatClass L S) = Quot.mk _ b :=
  (he.transport_reading hi hp ha hr h).flatClass h'

theorem gauge.reading (hg : gauge A B u v) (h : ReadsFlat A u H k adjoint K a) :
    ReadsFlat B v H k adjoint K a := by
  obtain ⟨e,hp,ha,he,hi⟩ := hg
  obtain ⟨R,hr,F,hF⟩ := h
  have ht (p : P) : e p ∈ e '' R ↔ p ∈ R := e.injective.mem_set_image
  exact ⟨_,he.reduction hi hp ha ht hr,_,he.transport_reading hi hp ha ht hF⟩

theorem gauge.reading_iff (hg : gauge A B u v) (H : Charts G Z η) (k : η)
    (adjoint : Z → Z) (K : Subgroup G) (L : LieCharts G) (a : Connection L S) :
    ReadsFlat A u H k adjoint K a ↔ ReadsFlat B v H k adjoint K a :=
  ⟨hg.reading,hg.symm.reading⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end

noncomputable section
open Set Filter
open scoped Topology ContDiff
open NzLean.VariationNonabelianHodgeStructure
open NzLean.VariationNonabelianHodgeStructure.RadialCoordinates
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 2400000

variable {P Q S G E F ι ν Z κ η : Type*}
  [TopologicalSpace P] [TopologicalSpace Q]
  [TopologicalSpace S] [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {A : Atlas P E S G ι} {B : Atlas Q F S G ν}
  {u : FixedTensor ι E Z} {v : FixedTensor ν F Z} {e : P ≃ₜ Q}

variable {L : LieCharts G} {a b : Connection L S} {R : Set P}
    {H : Charts G Z η} {k : η} {adjoint : Z → Z} {K : Subgroup G}
    {T : Type*} [TopologicalSpace T] (m : T ≃ₜ S)

omit [Group G] [TopologicalSpace G] in
theorem SmoothAt.marked {s : S → P} {y : T}
    (h : SmoothAt A s (m y)) : SmoothAt (markedPullbackAtlas m A) (s ∘ m) y := by
  refine ⟨h.1.comp m.continuous.continuousAt,?_⟩
  intro p hp
  have he : A.π p = m y := m.symm_apply_eq.mp hp
  obtain ⟨i,j,hi,hj,hc⟩ := h.2 p he
  refine ⟨i,j,hi,hj,?_⟩
  simpa only [markedPullbackAtlas,Function.comp_apply,m.apply_symm_apply] using hc

omit [TopologicalSpace G] in
theorem Reduction.marked (h : Reduction A K R) : Reduction (markedPullbackAtlas m A) K R := by
  intro x
  obtain ⟨s,hs⟩ := h (m x)
  refine ⟨s ∘ m,?_⟩
  filter_upwards [m.continuous.continuousAt.eventually hs] with y hy
  refine ⟨(congrArg m.symm hy.1).trans (m.symm_apply_apply y),hy.2.1.marked m,?_⟩
  intro p hp
  exact hy.2.2 p (m.symm_apply_eq.mp hp)

def Frame.marked (F : Frame A) : Frame (markedPullbackAtlas m A) where
  value := F.value ∘ m
  base x := (congrArg m.symm (F.base _)).trans (m.symm_apply_apply x)
  one x := F.one (m x)
  mul x := F.mul (m x)
  free x := F.free (m x)

theorem marked_flatAt {s : T → P} {y : T} :
    FlatAt (markedPullbackAtlas m A) u R H k adjoint s y ↔
    FlatAt A u R H k adjoint (s ∘ m.symm) (m y) := by
  have eq (p : P) : A.π p = m y ↔ m.symm (A.π p) = y := m.symm_apply_eq.symm
  simp only [FlatAt,Function.comp_apply,m.symm_apply_apply,eq,markedPullbackAtlas]
  rfl

theorem Interprets.marked {F : Frame A} (h : Interprets A u R H k adjoint a F) :
    Interprets (markedPullbackAtlas m A) u R H k adjoint
      (pullConnection L m a) (F.marked m) := by
  intro s x r hs hp
  have hs' : (s ∘ m.symm) (m x) = A.R r (F.value (m x)) := by
    rw [Function.comp_apply,m.symm_apply_apply]
    exact hs
  have ht : Tendsto m.symm (𝓝 (m x)) (𝓝 x) := by
    simpa only [m.symm_apply_apply] using (m.symm.continuous.continuousAt (x := m x)).tendsto
  have hp' : ∀ᶠ y in 𝓝 (m x), A.π ((s ∘ m.symm) y) = y := by
    filter_upwards [ht.eventually hp] with y hy
    exact m.symm.injective hy
  have hf := h _ _ _ hs' hp'
  constructor
  · intro hu
    have hv : ∀ᶠ z in 𝓝 (m x), FlatAt A u R H k adjoint (s ∘ m.symm) z := by
      filter_upwards [ht.eventually hu] with z hz
      simpa only [m.apply_symm_apply] using (marked_flatAt m).mp hz
    filter_upwards [m.continuous.continuousAt.eventually (hf.mp hv)] with y hy
    rw [Function.comp_apply,m.symm_apply_apply] at hy
    exact hy
  · intro hu
    have hv : ∀ᶠ z in 𝓝 (m x), (s ∘ m.symm) z = A.R (a.val (m x) z * r) (F.value z) := by
      filter_upwards [ht.eventually hu] with z hz
      change s (m.symm z) = A.R (a.val (m x) (m (m.symm z)) * r) (F.value (m (m.symm z))) at hz
      rw [m.apply_symm_apply] at hz
      exact hz
    filter_upwards [m.continuous.continuousAt.eventually (hf.mpr hv)] with y hy
    exact (marked_flatAt m).mpr hy

theorem ReadsFlat.marked (h : ReadsFlat A u H k adjoint K a) :
    ReadsFlat (markedPullbackAtlas m A) u H k adjoint K (pullConnection L m a) := by
  obtain ⟨R,hr,F,hF⟩ := h
  exact ⟨_,hr.marked m,_,hF.marked m⟩

theorem marked_reading_iff (A : Atlas P E S G ι) (u : FixedTensor ι E Z)
    (H : Charts G Z η) (k : η) (adjoint : Z → Z) (K : Subgroup G)
    (L : LieCharts G) (a : Connection L S) :
    ReadsFlat (markedPullbackAtlas m A) u H k adjoint K (pullConnection L m a) ↔
    ReadsFlat A u H k adjoint K a := by
  refine ⟨fun h => ?_,ReadsFlat.marked m⟩
  have ht := h.marked m.symm
  have ha : pullConnection L m.symm (pullConnection L m a) = a := by
    apply Subtype.ext
    funext x y
    change a.val (m (m.symm x)) (m (m.symm y)) = a.val x y
    rw [m.apply_symm_apply,m.apply_symm_apply]
  have hA : markedPullbackAtlas m.symm (markedPullbackAtlas m A) = A := by
    have he : m ∘ (m.symm ∘ A.π) = A.π := funext fun _ => m.apply_symm_apply _
    simp only [markedPullbackAtlas,Homeomorph.symm_symm,he]
  rwa [ha,hA] at ht

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom
end
