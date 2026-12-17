import ComplexFiberBundle.Cohomology.KodairaSpencer.FlabbyCechComparison

set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6
set_option maxHeartbeats 2700000
noncomputable section
open Filter TopologicalSpace
open scoped Manifold Topology
open NonlinearHodge.PaperGeometry
open NonlinearHodge.PaperGeometry.Submersion
open NzLean.HolomorphicConnections.TangentExtensionEvaluation.Cech
namespace NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
universe u
variable {X S E B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)

section DirectImage

variable {A : Type u} [AddCommGroup A]

structure LocalClass (F : Cech.Coeff X A) (s : S) where
  dom : Opens S
  mem : s ∈ dom
  cls : HOne F (inverseOpen hf dom)

def Restricts {F : Cech.Coeff X A} {s : S}
    (p q : LocalClass hf F s) : Prop :=
  ∃ i : q.dom ≤ p.dom, resH (inverse_le hf i) p.cls = q.cls

abbrev OneGerm (F : Cech.Coeff X A) (s : S) :=
  Quot (Restricts (F := F) (s := s) hf)

def germ (F : Cech.Coeff X A) (V : Opens S)
    (a : HOne F (inverseOpen hf V)) {s : S} (hs : s ∈ V) :
    OneGerm hf F s :=
  Quot.mk (Restricts (F := F) (s := s) hf) ⟨V,hs,a⟩

variable {F : Cech.Coeff X A} {s : S}

def Common (p q : LocalClass hf F s) : Prop :=
  ∃ U : Opens S, s ∈ U ∧ ∃ (i : U ≤ p.dom) (j : U ≤ q.dom),
    resH (inverse_le hf i) p.cls = resH (inverse_le hf j) q.cls

theorem common_symm {p q : LocalClass hf F s} (h : Common hf p q) :
    Common hf q p := by
  obtain ⟨U,hs,i,j,e⟩ := h
  exact ⟨U,hs,j,i,e.symm⟩

theorem common_trans {p q r : LocalClass hf F s}
    (h : Common hf p q) (k : Common hf q r) : Common hf p r := by
  obtain ⟨U,hs,i,j,e⟩ := h
  obtain ⟨V,ht,l,m,d⟩ := k
  have iu : U ⊓ V ≤ U := inf_le_left
  have iv : U ⊓ V ≤ V := inf_le_right
  have eu := congrArg (resH (F := F) (inverse_le hf iu)) e
  have ev := congrArg (resH (F := F) (inverse_le hf iv)) d
  simp only [resComp] at eu ev
  exact ⟨U ⊓ V,⟨hs,ht⟩,le_trans iu i,le_trans iv m,eu.trans ev⟩

theorem common_of_restricts {p q : LocalClass hf F s}
    (h : Restricts hf p q) : Common hf p q := by
  obtain ⟨i,e⟩ := h
  exact ⟨q.dom,q.mem,i,le_refl q.dom,e.trans (resSelf q.cls).symm⟩

/-- Equality in the neighborhood colimit means equality on a common
smaller neighborhood of the base point. -/
theorem germs_equal {V W : Opens S} (a : HOne F (inverseOpen hf V))
    (b : HOne F (inverseOpen hf W)) (hs : s ∈ V) (ht : s ∈ W) :
    germ hf F V a hs = germ hf F W b ht ↔
      ∃ U : Opens S, s ∈ U ∧ ∃ (i : U ≤ V) (j : U ≤ W),
        resH (inverse_le hf i) a = resH (inverse_le hf j) b := by
  let p : LocalClass hf F s := ⟨V,hs,a⟩
  let q : LocalClass hf F s := ⟨W,ht,b⟩
  change (Quot.mk (Restricts (F := F) (s := s) hf) p =
    Quot.mk (Restricts (F := F) (s := s) hf) q) ↔ Common hf p q
  constructor
  · intro h
    let test : OneGerm hf F s → Prop :=
      Quot.lift (fun t : LocalClass hf F s => Common hf p t) (by
        intro v w e
        have c := common_of_restricts hf e
        exact propext ⟨fun hv => common_trans hf hv c,
          fun hw => common_trans hf hw (common_symm hf c)⟩)
    have h0 : Common hf p p := ⟨p.dom,p.mem,le_rfl,le_rfl,rfl⟩
    exact Eq.mp (congrArg test h) h0
  · intro h
    obtain ⟨U,hu,i,j,e⟩ := h
    let r : LocalClass hf F s := ⟨U,hu,resH (inverse_le hf i) p.cls⟩
    have hp : Restricts hf p r := ⟨i,rfl⟩
    have hq : Restricts hf q r := ⟨j,e.symm⟩
    exact (Quot.sound hp).trans (Quot.sound hq).symm

/-- Sections of the associated sheaf of V ↦ H¹(f⁻¹V,F). -/
abbrev R1Sections (F : Cech.Coeff X A) (V : Opens S) :=
  {g : ((s : V) → OneGerm hf F s.val) //
    ∀ s : V, ∃ (W : Opens S) (_ : s.val ∈ W)
      (a : HOne F (inverseOpen hf W)),
      ∀ (t : V) (ht : t.val ∈ W), g t = germ hf F W a ht}

def eta (F : Cech.Coeff X A) (V : Opens S)
    (a : HOne F (inverseOpen hf V)) : R1Sections hf F V :=
  ⟨fun s => germ hf F V a s.property,
    fun s => ⟨V,s.property,a,fun _ _ => rfl⟩⟩

def resOne {U V : Opens S} (i : U ≤ V) (b : R1Sections hf F V) :
    R1Sections hf F U :=
  ⟨fun s => b.val ⟨s.val,i s.property⟩, by
    intro s
    obtain ⟨W,hs,a,ha⟩ := b.property ⟨s.val,i s.property⟩
    exact ⟨W,hs,a,fun t ht => ha ⟨t.val,i t.property⟩ ht⟩⟩

theorem res_eta (F : Cech.Coeff X A) {U V : Opens S} (i : U ≤ V)
    (a : HOne F (inverseOpen hf V)) :
    resOne hf i (eta hf F V a) = eta hf F U (resH (inverse_le hf i) a) := by
  apply Subtype.ext
  funext s
  apply Quot.sound
  exact ⟨i,rfl⟩

theorem locally_eta (V : Opens S) (g : R1Sections hf F V) (s : V) :
    ∃ W : Opens S, s.val ∈ W ∧ ∃ (i : W ≤ V)
      (a : HOne F (inverseOpen hf W)), resOne hf i g = eta hf F W a := by
  obtain ⟨W,hW,a,ha⟩ := g.property s
  have j : V ⊓ W ≤ W := inf_le_right
  refine ⟨V ⊓ W,⟨s.property,hW⟩,inf_le_left,resH (inverse_le hf j) a,?_⟩
  rw [← res_eta hf F j a]
  apply Subtype.ext
  funext t
  exact ha ⟨t.val,t.property.1⟩ t.property.2

theorem glue (V : Opens S) {I : Type u} (U : I → Opens S)
    (inc : ∀ i, U i ≤ V) (cover : ∀ s : V, ∃ i, s.val ∈ U i)
    (g : ∀ i, R1Sections hf F (U i))
    (agree : ∀ i j (x : S) (hi : x ∈ U i) (hj : x ∈ U j),
      (g i).val ⟨x,hi⟩ = (g j).val ⟨x,hj⟩) :
    ∃! b : R1Sections hf F V, ∀ i, resOne hf (inc i) b = g i := by
  let n : V → I := fun t => Classical.choose (cover t)
  have hn (t : V) : t.val ∈ U (n t) := Classical.choose_spec (cover t)
  let z : (t : V) → OneGerm hf F t.val :=
    fun t => (g (n t)).val ⟨t.val,hn t⟩
  have hz (t : V) (i : I) (hi : t.val ∈ U i) :
      z t = (g i).val ⟨t.val,hi⟩ := agree (n t) i t.val (hn t) hi
  let b : R1Sections hf F V := ⟨z, by
    intro t
    obtain ⟨W,hW,c,hc⟩ := (g (n t)).property ⟨t.val,hn t⟩
    have j : U (n t) ⊓ W ≤ W := inf_le_right
    refine ⟨U (n t) ⊓ W,⟨hn t,hW⟩,resH (inverse_le hf j) c,?_⟩
    intro y hy
    have e : germ hf F W c hy.2 =
        germ hf F (U (n t) ⊓ W) (resH (inverse_le hf j) c) hy := by
      apply Quot.sound
      exact ⟨j,rfl⟩
    exact (hz y (n t) hy.1).trans ((hc ⟨y.val,hy.1⟩ hy.2).trans e)⟩
  refine ⟨b,?_,?_⟩
  · intro i
    apply Subtype.ext
    funext t
    exact hz ⟨t.val,inc i t.property⟩ i t.property
  · intro d hd
    apply Subtype.ext
    funext t
    exact congrArg (fun a : R1Sections hf F (U (n t)) =>
      a.val ⟨t.val,hn t⟩) (hd (n t))

/-- In the pushed-forward resolution the cokernel is taken locally
on the base. This characterizes equality of images of quotient sections. -/
theorem direct_cokernel (V : Opens S)
    (p q : Code F (inverseOpen hf V)) :
    eta hf F V (clQ p) = eta hf F V (clQ q) ↔
      ∀ t : V, ∃ W : Opens S, t.val ∈ W ∧ W ≤ V ∧
        ∃ z : X → A, ∀ x, x ∈ inverseOpen hf W →
          q.rep x - p.rep x - z ∈ F x := by
  constructor
  · intro h t
    have e : germ hf F V (clQ p) t.property = germ hf F V (clQ q) t.property :=
      congrArg (fun b : R1Sections hf F V => b.val t) h
    obtain ⟨W,hW,i,j,hij⟩ :=
      (germs_equal hf (clQ p) (clQ q) t.property t.property).mp e
    exact ⟨W,hW,i,(eq_classes (trim (inverse_le hf i) p)
      (trim (inverse_le hf j) q)).mp hij⟩
  · intro h
    apply Subtype.ext
    funext t
    obtain ⟨W,hW,i,hi⟩ := h t
    exact (germs_equal hf (clQ p) (clQ q) t.property t.property).mpr
      ⟨W,hW,i,i,(eq_classes (trim (inverse_le hf i) p)
        (trim (inverse_le hf i) q)).mpr hi⟩

/-- The degree-one edge from cohomology of global sections to global
sections of the cohomology sheaf of the pushed-forward resolution. -/
def edgeOne (F : Cech.Coeff X A) (a : HOne F ⊤) : R1Sections hf F ⊤ :=
  eta hf F ⊤ (resH (show inverseOpen hf ⊤ ≤ (⊤ : Opens X) from le_top) a)

theorem edgeOne_restrict (F : Cech.Coeff X A) (a : HOne F ⊤) (V : Opens S) :
    resOne hf (show V ≤ (⊤ : Opens S) from le_top) (edgeOne hf F a) =
      eta hf F V (resH (show inverseOpen hf V ≤ (⊤ : Opens X) from le_top) a) := by
  unfold edgeOne
  rw [res_eta, resComp]

theorem jointly_local {V : Opens S} (g h : R1Sections hf F V) (s : V) :
    ∃ W : Opens S, s.val ∈ W ∧ ∃ (i : W ≤ V)
      (p q : HOne F (inverseOpen hf W)),
      resOne hf i g = eta hf F W p ∧ resOne hf i h = eta hf F W q := by
  obtain ⟨U,hU,i,p,hp⟩ := locally_eta hf V g s
  obtain ⟨W,hW,j,q,hq⟩ := locally_eta hf V h s
  have l : U ⊓ W ≤ U := inf_le_left
  have r : U ⊓ W ≤ W := inf_le_right
  refine ⟨U ⊓ W,⟨hU,hW⟩,le_trans l i,
    resH (inverse_le hf l) p,resH (inverse_le hf r) q,?_,?_⟩
  · exact (congrArg (resOne (F := F) hf l) hp).trans (res_eta hf F l p)
  · exact (congrArg (resOne (F := F) hf r) hq).trans (res_eta hf F r q)

variable [Module ℂ A]

theorem mix_germs {V W : Opens S} {a b : X → ℂ}
    (ha : Acts F (inverseOpen hf V) a) (hb : Acts F (inverseOpen hf V) b)
    (ha' : Acts F (inverseOpen hf W) a) (hb' : Acts F (inverseOpen hf W) b)
    (p q : HOne F (inverseOpen hf V)) (p' q' : HOne F (inverseOpen hf W))
    (hv : s ∈ V) (hw : s ∈ W)
    (hp : germ hf F V p hv = germ hf F W p' hw)
    (hq : germ hf F V q hv = germ hf F W q' hw) :
    germ hf F V (mixH ha hb p q) hv = germ hf F W (mixH ha' hb' p' q') hw := by
  obtain ⟨Y,hY,i,j,e⟩ := (germs_equal hf p p' hv hw).mp hp
  obtain ⟨Z,hZ,k,l,d⟩ := (germs_equal hf q q' hv hw).mp hq
  have iy : Y ⊓ Z ≤ Y := inf_le_left
  have iz : Y ⊓ Z ≤ Z := inf_le_right
  have v : Y ⊓ Z ≤ V := le_trans iy i
  have w : Y ⊓ Z ≤ W := le_trans iy j
  have ep := congrArg (resH (F := F) (inverse_le hf iy)) e
  have eq := congrArg (resH (F := F) (inverse_le hf iz)) d
  simp only [resComp] at ep eq
  have a0 := acts_res (inverse_le hf v) ha
  have b0 := acts_res (inverse_le hf v) hb
  apply (germs_equal hf (mixH ha hb p q) (mixH ha' hb' p' q') hv hw).mpr
  refine ⟨Y ⊓ Z,⟨hY,hZ⟩,v,w,?_⟩
  rw [res_mix (inverse_le hf v) ha hb a0 b0 p q,
    res_mix (inverse_le hf w) ha' hb' a0 b0 p' q']
  exact congrArg₂ (mixH a0 b0) ep eq

/-- The local description of a linear combination in the higher direct
image. The next lemma proves existence and uniqueness for arbitrary
sections, including sections with no single global representative. -/
def LinearValue {V : Opens S} {a b : X → ℂ}
    (ha : Acts F (inverseOpen hf V) a) (hb : Acts F (inverseOpen hf V) b)
    (g h z : R1Sections hf F V) : Prop :=
  ∀ (W : Opens S) (i : W ≤ V) (p q : HOne F (inverseOpen hf W)),
    resOne hf i g = eta hf F W p → resOne hf i h = eta hf F W q →
    resOne hf i z = eta hf F W
      (mixH (acts_res (inverse_le hf i) ha) (acts_res (inverse_le hf i) hb) p q)

theorem mix_existsUnique {V : Opens S} {a b : X → ℂ}
    (ha : Acts F (inverseOpen hf V) a) (hb : Acts F (inverseOpen hf V) b)
    (g h : R1Sections hf F V) :
    ∃! z : R1Sections hf F V, LinearValue hf ha hb g h z := by
  let μ (W : Opens S) (i : W ≤ V) (p q : HOne F (inverseOpen hf W)) :=
    mixH (acts_res (inverse_le hf i) ha) (acts_res (inverse_le hf i) hb) p q
  have value (s : V) : ∃ z : OneGerm hf F s.val,
      ∀ (U : Opens S) (hU : s.val ∈ U) (i : U ≤ V)
        (p q : HOne F (inverseOpen hf U)),
        resOne hf i g = eta hf F U p → resOne hf i h = eta hf F U q →
        z = germ hf F U (μ U i p q) hU := by
    obtain ⟨W,hW,j,p,q,ep,eq⟩ := jointly_local hf g h s
    refine ⟨germ hf F W (μ W j p q) hW,?_⟩
    intro U hU i p' q' ep' eq'
    have e₁ : germ hf F W p hW = germ hf F U p' hU :=
      (congrArg (fun t : R1Sections hf F W => t.val ⟨s.val,hW⟩) ep).symm.trans
        (congrArg (fun t : R1Sections hf F U => t.val ⟨s.val,hU⟩) ep')
    have e₂ : germ hf F W q hW = germ hf F U q' hU :=
      (congrArg (fun t : R1Sections hf F W => t.val ⟨s.val,hW⟩) eq).symm.trans
        (congrArg (fun t : R1Sections hf F U => t.val ⟨s.val,hU⟩) eq')
    exact mix_germs hf (acts_res (inverse_le hf j) ha)
      (acts_res (inverse_le hf j) hb) (acts_res (inverse_le hf i) ha)
      (acts_res (inverse_le hf i) hb) p q p' q' hW hU e₁ e₂
  let z : (s : V) → OneGerm hf F s.val := fun s => Classical.choose (value s)
  have hz (s : V) := Classical.choose_spec (value s)
  let r : R1Sections hf F V := ⟨z, by
    intro s
    obtain ⟨W,hW,j,p,q,ep,eq⟩ := jointly_local hf g h s
    exact ⟨W,hW,μ W j p q,fun t ht => hz t W ht j p q ep eq⟩⟩
  refine ⟨r,?_,?_⟩
  · intro W j p q ep eq
    apply Subtype.ext
    funext t
    exact hz ⟨t.val,j t.property⟩ W t.property j p q ep eq
  · intro t ht
    apply Subtype.ext
    funext s
    obtain ⟨W,hW,j,p,q,ep,eq⟩ := jointly_local hf g h s
    exact (congrArg (fun w : R1Sections hf F W => w.val ⟨s.val,hW⟩)
      (ht W j p q ep eq)).trans (hz s W hW j p q ep eq).symm

def combine {V : Opens S} {a b : X → ℂ}
    (ha : Acts F (inverseOpen hf V) a) (hb : Acts F (inverseOpen hf V) b)
    (g h : R1Sections hf F V) : R1Sections hf F V :=
  Classical.choose (mix_existsUnique hf ha hb g h).exists

theorem combination_eq {V : Opens S} {a b : X → ℂ}
    (ha : Acts F (inverseOpen hf V) a) (hb : Acts F (inverseOpen hf V) b)
    {g h z : R1Sections hf F V} (hz : LinearValue hf ha hb g h z) :
    z = combine hf ha hb g h := by
  have e := mix_existsUnique hf ha hb g h
  exact e.unique hz (Classical.choose_spec e.exists)

end DirectImage

/-! The geometric coefficient sheaves. -/

/-- Components of sections of f*TS in the actual base tangent charts. -/
def pullTerms (f : X → S) (x : X) : Set (X → B) :=
  {q | ∀ᶠ y in 𝓝 x, ∀ c : S, f y ∈ (chartAt B c).source →
    MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,B)
      (fun z : X => (mfderiv 𝓘(ℂ,B) 𝓘(ℂ,B)
        (fun t : S => chartAt B c t) (f z) (q z) : B)) y}

abbrev pulled (f : X → S) :=
  frameGroup E (pullTerms (E := E) (B := B) f)

theorem along_coordinates (f : X → S) (x : X) :
    alongAt (E := E) (B := B) f x =
      generatedGerms x (pullTerms (E := E) (B := B) f x) := rfl

theorem along_inclusion (f : X → S) (x : X) :
    alongAt (E := E) (B := B) f x ≤ pulled (E := E) (B := B) f x := by
  rw [along_coordinates (E := E) (B := B) f x]
  apply generatedGerms_le (pulled (E := E) (B := B) f x)
  · intro p hp
    exact FrameGerm.basic hp
  · intro p q hp he
    exact FrameGerm.agree hp he.symm

theorem pulled_nearby (f : X → S) (x : X) (q : X → B)
    (h : q ∈ pulled (E := E) (B := B) f x) :
    ∀ᶠ y in 𝓝 x, q ∈ pulled (E := E) (B := B) f y := by
  have hp : ∀ (z : X) (t : X → B),
      t ∈ pullTerms (E := E) (B := B) f z →
      ∀ᶠ y in 𝓝 z, t ∈ pullTerms (E := E) (B := B) f y := by
    intro z t ht
    simp only [pullTerms, Set.mem_ofPred_eq] at ht ⊢
    exact near_twice ht
  exact frame_nearby (M := E) (P := pullTerms (E := E) (B := B) f)
    (x := x) (t := q) hp h

abbrev relative (f : X → S) (P : X → Set (X → E)) :=
  localKernel (frameGroup E P)
    (addProjection (tangentDf (E := E) (B := B) f))

/-- A holomorphic base scalar acts on vertical sections by pullback.
The two conditions are regularity and the kernel equation for df. -/
theorem scalarOn (P : X → Set (X → E)) {V W : Opens S} (i : W ≤ V)
    {a : S → ℂ} (ha : ∀ y : S, y ∈ V →
      MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) a y) :
    Acts (relative (E := E) (B := B) f P) (inverseOpen hf W) (a ∘ f) := by
  intro x hx t ht
  change ∀ᶠ y in 𝓝 x, FrameGerm E P y t ∧
    tangentDf (E := E) (B := B) f y (t y) = 0 at ht
  change ∀ᶠ y in 𝓝 x, FrameGerm E P y (fun z => (a ∘ f) z • t z) ∧
    tangentDf (E := E) (B := B) f y ((a ∘ f) y • t y) = 0
  filter_upwards [(inverseOpen hf W).isOpen.mem_nhds hx,ht] with y hy hty
  constructor
  · refine FrameGerm.scale (a := a ∘ f) ?_ hty.1
    filter_upwards [(inverseOpen hf W).isOpen.mem_nhds hy] with z hz
    exact (ha (f z) (i (show f z ∈ W from hz))).comp z (hf z)
  · rw [map_smul, hty.2, smul_zero]

abbrev FieldFamily (P : X → Set (X → E)) :=
  (V : Opens S) → BaseField (B := B) V →
    R1Sections hf (relative (E := E) (B := B) f P) V

/-- Compatibility with restriction and with O_S-linear combinations
of local holomorphic vector fields. -/
def SheafLinear (P : X → Set (X → E)) (L : FieldFamily hf P) : Prop :=
  (∀ (V U : Opens S) (i : U ≤ V)
      (v : BaseField (B := B) V) (w : BaseField (B := B) U),
      (∀ t : U, v.val ⟨t.val,i t.property⟩ = w.val t) →
      resOne hf i (L V v) = L U w) ∧
  ∀ (V : Opens S) (a b : S → ℂ)
    (ha : ∀ y : S, y ∈ V → MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) a y)
    (hb : ∀ y : S, y ∈ V → MDifferentiableAt 𝓘(ℂ,B) 𝓘(ℂ,ℂ) b y)
    (v w z : BaseField (B := B) V),
    (∀ y : V, z.val y = a y.val • v.val y + b y.val • w.val y) →
    L V z = combine hf (scalarOn hf P (le_refl V) ha)
      (scalarOn hf P (le_refl V) hb) (L V v) (L V w)

/-- H⁰(S,Ω_S ⊗ R¹f_*T_{X/S}) in the finite-rank sheaf Hom description. -/
abbrev GlobalForm (P : X → Set (X → E)) :=
  {L : FieldFamily hf P // SheafLinear hf P L}

end NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
end
