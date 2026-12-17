import ComplexFiberBundle.Geometry.HodgeVariation.SmoothTypePresentation

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


variable {P E ι : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas P E S G ι} {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η}

/-- One of the actual smooth local trivializations above each point. -/
def patch (h : Principal A D H) (x : S) : PrincipalPatch A D H x :=
  Classical.choice (h.patches x)

/-- The ratio in any pointwise frame is the unique right multiplier. -/
theorem frame_ratio (h : Principal A D H) {y : S} {p q : P} {g : G}
    (hp : A.π p = y) (hq : q = A.R g p) :
    ((patch h y).ρ p)⁻¹ * (patch h y).ρ q = g := by
  let C := patch h y
  have ht : A.R (C.ρ p) (C.σ y) = p := by
    have hh := C.trivial p (by rw [hp]; exact C.mem)
    rwa [hp] at hh
  have hm : A.R (C.ρ p * g) (C.σ y) = q := by rw [← h.act,ht,hq]
  change (C.ρ p)⁻¹ * C.ρ q = g
  rw [← hm,C.inverse _ C.mem,inv_mul_cancel_left]

/-- Coordinates in a pointwise chosen frame need not be smooth.
The ratio relative to a single smooth section equals the corresponding
smooth group coordinate on the entire trivialization domain. -/
theorem patch_coordinate (h : Principal A D H) {i y : S}
    (hi : y ∈ (patch h i).V) (p : P) (hp : A.π p = y) :
    ((patch h y).ρ ((patch h i).σ y))⁻¹ * (patch h y).ρ p = (patch h i).ρ p := by
  apply frame_ratio h ((patch h i).projects y hi)
  have eq := (patch h i).trivial p (by rwa [hp])
  rw [hp] at eq
  exact eq.symm

private theorem smooth_ratio (h : Principal A D H) {i x : S} (hi : x ∈ (patch h i).V)
    (τ : S → P) (hπ : ∀ᶠ y in 𝓝 x, A.π (τ y) = y)
    (hc : ContinuousAt τ x)
    (hs : ∀ k j, x ∈ (D.c k).source → τ x ∈ (A.c j).source →
      ContDiffAt ℝ ∞ ((A.c j) ∘ τ ∘ (D.c k).symm) (D.c k x)) :
    SmoothGroupAt D H (fun y => ((patch h y).ρ ((patch h i).σ y))⁻¹ *
      (patch h y).ρ (τ y)) x := by
  let C := patch h i
  let f := fun y => ((patch h y).ρ (C.σ y))⁻¹ * (patch h y).ρ (τ y)
  have he : f =ᶠ[𝓝 x] C.ρ ∘ τ := by
    filter_upwards [C.op.mem_nhds hi,hπ] with y hy hpy
    exact patch_coordinate h hy (τ y) hpy
  have hp : A.π (τ x) ∈ C.V := by rwa [hπ.self_of_nhds]
  have hcc : ContinuousAt C.ρ (τ x) :=
    C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds hp)
  change SmoothGroupAt D H f x
  refine ⟨(hcc.comp hc).congr he.symm,?_⟩
  intro k j hk hj
  obtain ⟨l,hl⟩ := A.cover (τ x)
  let z := D.c k x
  let u := A.c l ∘ τ ∘ (D.c k).symm
  have hu : u z = A.c l (τ x) := by simp only [u,z,Function.comp_apply,(D.c k).left_inv hk]
  have hu' : (A.c l).symm (u z) = τ x := by rw [hu,(A.c l).left_inv hl]
  have hz : u z ∈ (A.c l).target := by rw [hu]; exact (A.c l).map_source hl
  have H₁ : A.π ((A.c l).symm (u z)) ∈ C.V := by rwa [hu']
  have H₂ : C.ρ ((A.c l).symm (u z)) ∈ (H.c j).source := by
    rw [hu']
    rw [he.self_of_nhds] at hj
    exact hj
  have hh := (C.coSmooth l j (u z) hz H₁ H₂).comp z (hs k l hk hl)
  have hb : Tendsto (D.c k).symm (𝓝 z) (𝓝 x) := by
    have hz' := ((D.c k).symm.continuousAt ((D.c k).map_source hk)).tendsto
    rwa [(D.c k).left_inv hk] at hz'
  apply hh.congr_of_eventuallyEq
  filter_upwards [hb.eventually he,hb.eventually
    (hc.eventually ((A.c l).open_source.eventually_mem hl))] with v hv hv'
  change H.c j (f ((D.c k).symm v)) =
    H.c j (C.ρ ((A.c l).symm (A.c l (τ ((D.c k).symm v)))))
  rw [hv,(A.c l).left_inv hv']
  rfl

private theorem local_frame_smooth (h : Principal A D H) {x j : S}
    (hj : x ∈ (patch h j).V) (k : κ) (l : ι) (hk : x ∈ (D.c k).source)
    (hl : (patch h j).σ x ∈ (A.c l).source) :
    ContDiffAt ℝ ∞ ((A.c l) ∘ (patch h j).σ ∘ (D.c k).symm) (D.c k x) := by
  obtain ⟨m,hm⟩ := H.cover 1
  have hs := (patch h j).smooth k m l (D.c k x) (H.c m 1)
    ((D.c k).map_source hk) ((H.c m).map_source hm)
    (by rwa [(D.c k).left_inv hk])
    (by rwa [(H.c m).left_inv hm,h.unit,(D.c k).left_inv hk])
  have cc : ContDiffAt ℝ ∞ (fun z : Fin 2 → ℝ => (z,H.c m 1)) (D.c k x) := by fun_prop
  simpa only [Function.comp_def,(H.c m).left_inv hm,h.unit] using hs.comp (D.c k x) cc

/-- A presentation of a smooth principal bundle. Pointwise frames
identify its fibers with the group, and on overlaps their ratios are
smooth transition functions. -/
def ofPrincipal (h : Principal A D H) : Presentation D H where
  U i := (patch h i).V
  op i := (patch h i).op
  mem i := (patch h i).mem
  frame i y := (patch h y).ρ ((patch h i).σ y)
  smooth := by
    intro i j x hi hj
    have hm := (patch h j).op.mem_nhds hj
    exact smooth_ratio h hi (patch h j).σ
      (mem_of_superset hm fun y hy => (patch h j).projects y hy)
      ((patch h j).cont.continuousAt hm) (local_frame_smooth h hj)

/-- The group representative of an arbitrary smooth local section in
the chosen local frame is smooth at the base point. -/
theorem section_smooth (h : Principal A D H) (τ : S → P) {x : S}
    (hπ : ∀ᶠ y in 𝓝 x, A.π (τ y) = y) (hc : ContinuousAt τ x)
    (hs : ∀ i j, x ∈ (D.c i).source → τ x ∈ (A.c j).source →
      ContDiffAt ℝ ∞ ((A.c j) ∘ τ ∘ (D.c i).symm) (D.c i x)) :
    SmoothGroupAt D H (fun y => ((ofPrincipal h).frame x y)⁻¹ * (patch h y).ρ (τ y)) x :=
  smooth_ratio h (patch h x).mem τ hπ hc hs

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end

noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes

variable {S G Z κ η : Type*} [TopologicalSpace S] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]

    {D : Charts S (Fin 2 → ℝ) κ} {H : Charts G Z η} {e : η}
    {P E ι : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q F ν : Type*} [TopologicalSpace Q] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Atlas P E S G ι} {B : Atlas Q F S G ν}

set_option maxHeartbeats 2400000

/-- Real smoothness in all pairs of total space charts. -/
def SmoothBundleMap (A : Atlas P E S G ι) (B : Atlas Q F S G ν) (f : P → Q) : Prop :=
  ∀ p i j, p ∈ (A.c i).source → f p ∈ (B.c j).source →
    ContDiffAt ℝ ∞ ((B.c j) ∘ f ∘ (A.c i).symm) (A.c i p)

/-- Existence of a smooth principal bundle isomorphism covering the identity. -/
def SmoothIsom (A : Atlas P E S G ι) (B : Atlas Q F S G ν) : Prop :=
  ∃ f : P ≃ₜ Q, (∀ p, B.π (f p) = A.π p) ∧
    (∀ p g, f (A.R g p) = B.R g (f p)) ∧ SmoothBundleMap A B f ∧ SmoothBundleMap B A f.symm

private def point (h : Principal A D H) (x : S) (g : G) := A.R g ((patch h x).σ x)

private def coord (h : Principal A D H) (p : P) := (patch h (A.π p)).ρ p

omit [Group G] [TopologicalSpace G] in
private theorem right_proj (A : Atlas P E S G ι) (g : G) (p : P) :
    A.π (A.R g p) = A.π p := ((A.fibers p _).mpr ⟨g,rfl⟩).symm

private theorem point_proj (h : Principal A D H) (x : S) (g : G) :
    A.π (point h x g) = x := by
  rw [point,right_proj,(patch h x).projects x (patch h x).mem]

private theorem coord_point (h : Principal A D H) (x : S) (g : G) :
    coord h (point h x g) = g := by
  rw [coord,point_proj]
  exact (patch h x).inverse x (patch h x).mem g

private theorem coord_right (h : Principal A D H) (p : P) (g : G) :
    coord h (A.R g p) = coord h p * g := by
  rw [coord, right_proj]
  exact inv_mul_eq_iff_eq_mul.mp (frame_ratio h (y := A.π p) (p := p) rfl rfl)

private def gauge (h : Principal A D H) (k : Principal B D H) (v : S → G) (p : P) :=
  point k (A.π p) (v (A.π p) * coord h p)

private theorem gauge_proj (h : Principal A D H) (k : Principal B D H) (v : S → G) (p : P) :
    B.π (gauge h k v p) = A.π p := point_proj k _ _

private theorem gauge_right (h : Principal A D H) (k : Principal B D H) (v : S → G)
    (p : P) (g : G) : gauge h k v (A.R g p) = B.R g (gauge h k v p) := by
  rw [gauge,gauge,right_proj,coord_right,point,point,k.act,mul_assoc]

private theorem gauge_left (h : Principal A D H) (k : Principal B D H) (v : S → G) (p : P) :
    gauge k h (fun x => (v x)⁻¹) (gauge h k v p) = p := by
  simp only [gauge,point_proj,coord_point,inv_mul_cancel_left]
  exact (patch h (A.π p)).trivial p (patch h (A.π p)).mem

/-- Composition through a chart of the intermediate space. -/
private theorem compose_in_chart {X Y Z' L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [TopologicalSpace Y] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']
    [NormedAddCommGroup L] [NormedSpace ℝ L] (c : OpenPartialHomeomorph Y L)
    (g : X → Y) (f : Y → Z') {x : X} (hx : g x ∈ c.source) (hc : ContinuousAt g x)
    (hf : ContDiffAt ℝ ∞ (f ∘ c.symm) (c (g x)))
    (hg : ContDiffAt ℝ ∞ (c ∘ g) x) : ContDiffAt ℝ ∞ (f ∘ g) x := by
  apply (hf.comp x hg).congr_of_eventuallyEq
  filter_upwards [hc.eventually (c.open_source.eventually_mem hx)] with t ht
  simp only [Function.comp_apply,c.left_inv ht]

private theorem inverse_tendsto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {c : OpenPartialHomeomorph X Y} {x : X} (hx : x ∈ c.source) :
    Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
  have ht := (c.symm.continuousAt (c.map_source hx)).tendsto
  rwa [c.left_inv hx] at ht

/-- For this implication smoothness of the map suffices. -/
theorem related_of_smooth_map (h : Principal A D H) (k : Principal B D H)
    (f : P → Q) (hf : Continuous f) (hp : ∀ p, B.π (f p) = A.π p)
    (hr : ∀ p g, f (A.R g p) = B.R g (f p)) (hs : SmoothBundleMap A B f) :
    (ofPrincipal h).Related (ofPrincipal k) := by
  refine ⟨fun y => (patch k y).ρ (f ((patch h y).σ y)),fun x => ?_⟩
  let C := patch h x
  have cc := C.cont.continuousAt (C.op.mem_nhds C.mem)
  have hπ : ∀ᶠ y in 𝓝 x, B.π ((f ∘ C.σ) y) = y := by
    filter_upwards [C.op.mem_nhds C.mem] with y hy
    rw [Function.comp_apply,hp,C.projects y hy]
  have hh : SmoothGroupAt D H (fun y => ((ofPrincipal k).frame x y)⁻¹ *
      (patch k y).ρ ((f ∘ C.σ) y)) x := by
    apply section_smooth k _ hπ (hf.continuousAt.comp cc)
    intro i j hi hj
    obtain ⟨l,hl⟩ := A.cover (C.σ x)
    let u := C.σ ∘ (D.c i).symm
    have hu : u (D.c i x) = C.σ x := by simp only [u,Function.comp_apply,(D.c i).left_inv hi]
    have hc : ContinuousAt u (D.c i x) := by
      unfold u
      exact ContinuousAt.comp (by rw [(D.c i).left_inv hi]; exact cc)
        ((D.c i).symm.continuousAt ((D.c i).map_source hi))
    apply compose_in_chart (A.c l) u ((B.c j) ∘ f) (by rwa [hu]) hc
    · rw [hu]
      exact hs _ l j hl hj
    · exact liftSmooth h C ((D.c i).map_source hi) ((D.c i).left_inv hi) hl
  apply hh.congr
  filter_upwards [C.op.mem_nhds C.mem] with y hy
  have hv := (patch h y).trivial (C.σ y) (by rw [C.projects y hy]; exact (patch h y).mem)
  rw [C.projects y hy] at hv
  have hz := frame_ratio k (y := y) (p := f ((patch h y).σ y)) (q := f (C.σ y))
    (g := (ofPrincipal h).frame x y)
    (by rw [hp,(patch h y).projects y (patch h y).mem]) (by rw [← hr]; exact congrArg f hv.symm)
  simp only [Function.comp_apply,inv_mul_eq_iff_eq_mul.mp hz,mul_assoc]

/-- In any two fixed principal product charts the new coordinate is a
smooth base-dependent left multiplication of the old coordinate. -/
private theorem gauge_local (h : Principal A D H) (k : Principal B D H) (v : S → G)
    {x : S} {p : P} (ha : A.π p ∈ (patch h x).V) (hb : A.π p ∈ (patch k x).V) :
    gauge h k v p = B.R ((((ofPrincipal k).frame x (A.π p))⁻¹ * v (A.π p) *
      (ofPrincipal h).frame x (A.π p)) * (patch h x).ρ p) ((patch k x).σ (A.π p)) := by
  have eq : ((ofPrincipal k).frame x (A.π p))⁻¹ * (v (A.π p) * coord h p) =
      (patch k x).ρ (gauge h k v p) := by
    have hp := patch_coordinate k hb (gauge h k v p) (gauge_proj h k v p)
    have ev : (patch k (A.π p)).ρ (gauge h k v p) = v (A.π p) * coord h p :=
      (patch k (A.π p)).inverse _ (patch k (A.π p)).mem _
    rw [ev] at hp
    exact hp
  have he : ((ofPrincipal h).frame x (A.π p))⁻¹ * coord h p = (patch h x).ρ p :=
    patch_coordinate h ha p rfl
  have ht := (patch k x).trivial (gauge h k v p) (by rwa [gauge_proj])
  rw [gauge_proj] at ht
  rw [← he,mul_assoc,mul_assoc,mul_inv_cancel_left,eq,ht]

variable [FiniteDimensional ℂ Z] [IsTopologicalGroup G]

open NonlinearHodge.PaperGeometry.MultiComplexRegularity

private theorem multiply_in_charts (hg : ComplexSemisimple H e)
    {f g : E → G} {p : E} (cf : ContinuousAt f p) (cg : ContinuousAt g p)
    (sf : ∀ j, f p ∈ (H.c j).source → ContDiffAt ℝ ∞ ((H.c j) ∘ f) p)
    (sg : ∀ j, g p ∈ (H.c j).source → ContDiffAt ℝ ∞ ((H.c j) ∘ g) p)
    {j : η} (hj : f p * g p ∈ (H.c j).source) :
    ContDiffAt ℝ ∞ (fun y => H.c j (f y * g y)) p := by
  let : CompleteSpace Z := FiniteDimensional.completeSpace ℂ Z
  obtain ⟨r,hr⟩ := H.cover (f p)
  obtain ⟨s,hs⟩ := H.cover (g p)
  let u := fun y : Z × Z => (H.c r).symm y.1 * (H.c s).symm y.2
  let a := (H.c r (f p),H.c s (g p))
  have mr := (H.c r).map_source hr
  have ms := (H.c s).map_source hs
  have ha : u a ∈ (H.c j).source := by
    simpa only [u,a,(H.c r).left_inv hr,(H.c s).left_inv hs] using hj
  have cu : ContinuousAt u a :=
    (((H.c r).symm.continuousAt mr).comp (f := Prod.fst) (x := a) continuousAt_fst).mul
      (((H.c s).symm.continuousAt ms).comp (f := Prod.snd) (x := a) continuousAt_snd)
  have hm : ContDiffAt ℝ ∞ ((H.c j) ∘ u) a := by
    apply contDiffAt_of_eventually_differentiableAt
    filter_upwards [continuousAt_fst.eventually ((H.c r).open_target.eventually_mem mr),
      continuousAt_snd.eventually ((H.c s).open_target.eventually_mem ms),
      cu.eventually ((H.c j).open_source.eventually_mem ha)] with y h₁ h₂ h₃
    exact hg.mult r s j y.1 y.2 h₁ h₂ h₃
  apply (hm.comp (f := fun y => (H.c r (f y),H.c s (g y))) p
    ((sf r hr).prodMk (sg s hs))).congr_of_eventuallyEq
  filter_upwards [cf.eventually ((H.c r).open_source.eventually_mem hr),
    cg.eventually ((H.c s).open_source.eventually_mem hs)] with y hy hy'
  simp only [Function.comp_apply,u,(H.c r).left_inv hy,(H.c s).left_inv hy']

omit [IsTopologicalGroup G] [Group G] [FiniteDimensional ℂ Z] in
private theorem smooth_patch_product {x : S} (C : PrincipalPatch B D H x)
    {b : E → S} {g : E → G} {p : E} (cb : ContinuousAt b p) (cg : ContinuousAt g p)
    (sb : ∀ i, b p ∈ (D.c i).source → ContDiffAt ℝ ∞ ((D.c i) ∘ b) p)
    (sg : ∀ i, g p ∈ (H.c i).source → ContDiffAt ℝ ∞ ((H.c i) ∘ g) p)
    (hb : b p ∈ C.V) {j : ν} (hj : B.R (g p) (C.σ (b p)) ∈ (B.c j).source) :
    ContDiffAt ℝ ∞ (fun y => B.c j (B.R (g y) (C.σ (b y)))) p := by
  obtain ⟨r,hr⟩ := D.cover (b p)
  obtain ⟨s,hs⟩ := H.cover (g p)
  have hm := C.smooth r s j (D.c r (b p)) (H.c s (g p))
    ((D.c r).map_source hr) ((H.c s).map_source hs)
    (by rwa [(D.c r).left_inv hr])
    (by rwa [(H.c s).left_inv hs,(D.c r).left_inv hr])
  apply (hm.comp (f := fun y => (D.c r (b y),H.c s (g y))) p
    ((sb r hr).prodMk (sg s hs))).congr_of_eventuallyEq
  filter_upwards [cb.eventually ((D.c r).open_source.eventually_mem hr),
    cg.eventually ((H.c s).open_source.eventually_mem hs)] with y hy hy'
  simp only [Function.comp_apply,(D.c r).left_inv hy,(H.c s).left_inv hy']

private theorem gauge_smooth (hg : ComplexSemisimple H e)
    (h : Principal A D H) (k : Principal B D H) (v : S → G)
    (hv : ∀ x, SmoothGroupAt D H
      (fun y => ((ofPrincipal k).frame x y)⁻¹ * v y * (ofPrincipal h).frame x y) x) :
    Continuous (gauge h k v) ∧ SmoothBundleMap A B (gauge h k v) := by
  suffices hall : ∀ p, ContinuousAt (gauge h k v) p ∧
      ∀ i j, p ∈ (A.c i).source → gauge h k v p ∈ (B.c j).source →
        ContDiffAt ℝ ∞ ((B.c j) ∘ gauge h k v ∘ (A.c i).symm) (A.c i p) from
    ⟨continuous_iff_continuousAt.mpr (fun p => (hall p).1),fun p => (hall p).2⟩
  intro p
  let x := A.π p
  let C := patch h x
  let T := patch k x
  let a := fun y => ((ofPrincipal k).frame x y)⁻¹ * v y * (ofPrincipal h).frame x y
  have ha : SmoothGroupAt D H a x := hv x
  have hp : ContinuousAt A.π p := A.cπ.continuousAt
  have hc : ContinuousAt C.ρ p :=
    C.contGroup.continuousAt ((C.op.preimage A.cπ).mem_nhds C.mem)
  have ht : ContinuousAt T.σ (A.π p) := T.cont.continuousAt (T.op.mem_nhds T.mem)
  have he : gauge h k v =ᶠ[𝓝 p] fun q => B.R (a (A.π q) * C.ρ q) (T.σ (A.π q)) := by
    filter_upwards [hp.eventually (C.op.eventually_mem C.mem),
      hp.eventually (T.op.eventually_mem T.mem)] with q hq hq'
    exact gauge_local h k v hq hq'
  constructor
  · apply ContinuousAt.congr _ he.symm
    have hh : ContinuousAt (fun q => (a (A.π q) * C.ρ q, T.σ (A.π q))) p :=
      ((ha.1.comp hp).mul hc).prodMk_nhds (ht.comp hp)
    exact k.joint.continuousAt.comp hh
  intro i j hi hj
  let w := A.c i p
  let r := (A.c i).symm
  let b := A.π ∘ r
  let t := C.ρ ∘ r
  have hw : w ∈ (A.c i).target := (A.c i).map_source hi
  have hr : r w = p := (A.c i).left_inv hi
  have hb : b w = A.π p := congrArg A.π hr
  have cr : ContinuousAt r w := (A.c i).symm.continuousAt hw
  have cb : ContinuousAt b w := A.cπ.continuousAt.comp cr
  have ct : ContinuousAt t w := ContinuousAt.comp (by rwa [hr]) cr
  have ca : ContinuousAt (a ∘ b) w := ContinuousAt.comp (by rw [hb]; exact ha.1) cb
  have sb : ∀ l, b w ∈ (D.c l).source → ContDiffAt ℝ ∞ ((D.c l) ∘ b) w :=
    fun l hl => h.projection i l w hw hl
  have st : ∀ l, t w ∈ (H.c l).source → ContDiffAt ℝ ∞ ((H.c l) ∘ t) w :=
    fun l hl => C.coSmooth i l w hw (by rw [show (A.c i).symm w = p from hr]; exact C.mem) hl
  have sa : ∀ l, (a ∘ b) w ∈ (H.c l).source → ContDiffAt ℝ ∞ ((H.c l) ∘ a ∘ b) w := by
    intro l hl
    obtain ⟨m,hm⟩ := D.cover (b w)
    apply compose_in_chart (D.c m) b ((H.c l) ∘ a) hm cb _ (sb m hm)
    rw [Function.comp_apply,hb] at hl
    rw [hb] at hm ⊢
    exact ha.2 m l hm hl
  let u := fun z => a (b z) * t z
  have su : ∀ l, u w ∈ (H.c l).source → ContDiffAt ℝ ∞ ((H.c l) ∘ u) w :=
    fun l hl => multiply_in_charts hg ca ct sa st hl
  have hj' : B.R (u w) (T.σ (b w)) ∈ (B.c j).source := by
    rw [he.self_of_nhds] at hj
    simpa only [u,t,b,Function.comp_apply,hr] using hj
  have hs := smooth_patch_product T cb (show ContinuousAt u w from ca.mul ct) sb su
    (by rw [hb]; exact T.mem) hj'
  apply hs.congr_of_eventuallyEq
  filter_upwards [(inverse_tendsto hi).eventually he] with y hy
  exact congrArg (B.c j) hy

/-- The pointwise change of frames defines an actual principal diffeomorphism.
Its inverse has pointwise inverse gauge and inverse local coefficients. -/
theorem related_iff_smoothIsom (hg : ComplexSemisimple H e)
    (h : Principal A D H) (k : Principal B D H) :
    (ofPrincipal h).Related (ofPrincipal k) ↔ SmoothIsom A B := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨cf,sf⟩ := gauge_smooth hg h k v hv
    obtain ⟨cg,sg⟩ := gauge_smooth hg k h (fun y => (v y)⁻¹) (by
      intro x
      apply (SmoothGroupAt.inv hg (hv x)).congr
      filter_upwards with y
      group)
    let f : P ≃ₜ Q := {
      toFun := gauge h k v
      invFun := gauge k h (fun y => (v y)⁻¹)
      left_inv := gauge_left h k v
      right_inv := fun q => by
        simpa only [inv_inv] using gauge_left k h (fun y => (v y)⁻¹) q
      continuous_toFun := cf
      continuous_invFun := cg }
    exact ⟨f,gauge_proj h k v,gauge_right h k v,sf,sg⟩
  · rintro ⟨f,hp,hr,hs,_⟩
    exact related_of_smooth_map h k f f.continuous hp hr hs

/-- The intrinsic quotient label distinguishes exactly the smooth
isomorphism classes of actual principal bundles. -/
theorem typeOf_ofPrincipal_eq_iff (hg : ComplexSemisimple H e)
    (h : Principal A D H) (k : Principal B D H) :
    Presentation.typeOf hg (ofPrincipal h) = Presentation.typeOf hg (ofPrincipal k) ↔
      SmoothIsom A B :=
  (Presentation.typeOf_eq_iff hg).trans (related_iff_smoothIsom hg h k)

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.BundleTypes
end
