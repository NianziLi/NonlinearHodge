import ComplexFiberBundle.Cohomology.KodairaSpencer.DirectImageClassGerms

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

section AdaptedAtlas

variable {ι Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {U₀ : CoverDolbeault.OpenCover X ι}
  (k : AdaptedFrames.Atlas (E := E) (B := B) f U₀ Z)

/-- Coordinates of TX in the adapted atlas. The horizontal component
is df applied to the field. The vertical component is computed by the
differential of the adapted chart. -/
def adaptedTerms (x : X) : Set (X → E) :=
  {a | (fun y : X => (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f y (a y) : B)) ∈
      pulled (E := E) (B := B) f x ∧
    ∃ i : ι, x ∈ U₀.U i ∧ ∃ g : X → Z,
      (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ,E) 𝓘(ℂ,Z) g y) ∧
      ∀ᶠ y in 𝓝 x, ∀ h : y ∈ U₀.U i, (k.totalD i ⟨y,h⟩ (a y)).2 = g y}

abbrev tangent := frameGroup E (adaptedTerms k)

abbrev verts := relative (E := E) (B := B) f (adaptedTerms k)

abbrev geometricMiddle :=
  homSectionsAt (pulled (E := E) (B := B) f) (tangent k)

/-- Hom(f*TS,T_{X/S}), the finite-dimensional description of
f*Ω_S ⊗ T_{X/S}. -/
abbrev tensors :=
  localKernel (geometricMiddle k)
    (homProjection (tangentDf (E := E) (B := B) f))

theorem tangent_inclusion (x : X) : tangentAt k x ≤ tangent k x := by
  change generatedGerms x (chartGerms k x) ≤ tangent k x
  apply generatedGerms_le (tangent k x)
  · intro a ha
    unfold chartGerms at ha
    change FrameGerm E (adaptedTerms k) x a
    apply FrameGerm.basic
    exact ⟨along_inclusion (E := E) (B := B) f x ha.1,ha.2⟩
  · intro p q hp he
    exact FrameGerm.agree hp he.symm

/-- Evaluation extends from the imported coordinate generators to their
whole holomorphic module by fiberwise complex linearity. -/
theorem middle_inclusion (x : X) (L : X → (B →ₗ[ℂ] E))
    (hL : L ∈ middleAt k x) : L ∈ geometricMiddle k x := by
  intro q hq
  change FrameGerm E (pullTerms (E := E) (B := B) f) x q at hq
  change FrameGerm E (adaptedTerms k) x (fun y => L y (q y))
  induction hq with
  | zero =>
    refine FrameGerm.agree FrameGerm.zero (Filter.Eventually.of_forall ?_)
    intro y
    exact (map_zero (L y)).symm
  | basic h =>
    exact tangent_inclusion k x (hL _ (germ_generator h))
  | sum _ _ ih jh =>
    refine FrameGerm.agree (FrameGerm.sum ih jh) (Filter.Eventually.of_forall ?_)
    intro y
    exact (map_add (L y) _ _).symm
  | opp _ ih =>
    refine FrameGerm.agree (FrameGerm.opp ih) (Filter.Eventually.of_forall ?_)
    intro y
    exact (map_neg (L y) _).symm
  | scale h _ ih =>
    refine FrameGerm.agree (FrameGerm.scale h ih) (Filter.Eventually.of_forall ?_)
    intro y
    exact (map_smul (L y) _ _).symm
  | agree _ e ih =>
    refine FrameGerm.agree ih ?_
    filter_upwards [e] with y hy
    exact congrArg (fun b : B => L y b) hy

theorem compareVert : CompareGerms (vertical k) (verts k) := by
  refine compare_kernel (F := tangentAt k) (G := tangent k)
    (addProjection (tangentDf (E := E) (B := B) f)) ?_ ?_
  · exact fun x _ h => tangent_inclusion k x h
  · exact fun _ _ _ h e => FrameGerm.agree h e

theorem compareTensor : CompareGerms (homVertical k) (tensors k) := by
  refine compare_kernel (F := middleAt k) (G := geometricMiddle k)
    (homProjection (tangentDf (E := E) (B := B) f)) (middle_inclusion k) ?_
  intro x L R h e q hq
  refine FrameGerm.agree (h q hq) ?_
  filter_upwards [e] with y hy
  exact congrArg (fun u : B →ₗ[ℂ] E => u (q y)) hy

/-- The all-cover Čech and unrestricted-resolution descriptions of
the actual vertical and tensor coefficient cohomology. -/
def verticalCechEquiv (D : Opens X) : Cech.H1 (verts k) D ≃ HOne (verts k) D :=
  allCovers (compareVert k)

def tensorCechEquiv (D : Opens X) : Cech.H1 (tensors k) D ≃ HOne (tensors k) D :=
  allCovers (compareTensor k)

theorem vertical_sections (D : Opens X) (a : X → E) :
    (∀ x, x ∈ D → a ∈ verts k x) ↔
      ∀ x, x ∈ D → FrameGerm E (adaptedTerms k) x a ∧
        mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x (a x) = 0 :=
  kernel_sections (tangent k)
    (addProjection (tangentDf (E := E) (B := B) f)) D a

/-- The tensor sections are exactly the fiberwise linear maps with
vertical image carrying local holomorphic sections of f*TS to local
holomorphic vertical sections. -/
theorem tensor_sections (D : Opens X) (L : X → (B →ₗ[ℂ] E)) :
    (∀ x, x ∈ D → L ∈ tensors k x) ↔
      (∀ x, x ∈ D → ∀ b : B,
        mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x (L x b) = 0) ∧
      (∀ W : Opens X, W ≤ D → ∀ q : X → B,
        (∀ x, x ∈ W → q ∈ pulled (E := E) (B := B) f x) →
        ∀ x, x ∈ W → (fun y => L y (q y)) ∈ verts k x) := by
  let d := tangentDf (E := E) (B := B) f
  have hc := kernel_sections (geometricMiddle k) (homProjection d) D L
  constructor
  · intro h
    have h0 := hc.mp h
    constructor
    · intro x hx b
      exact DFunLike.congr_fun (h0 x hx).2 b
    · intro W i q hq
      apply (vertical_sections k W (fun y => L y (q y))).mpr
      intro x hx
      exact ⟨(h0 x (i hx)).1 q (hq x hx),
        DFunLike.congr_fun (h0 x (i hx)).2 (q x)⟩
  · rintro ⟨hz,hev⟩
    apply hc.mpr
    intro x hx
    constructor
    · intro q hq
      have he : ∀ᶠ y in 𝓝 x,
          y ∈ D ∧ q ∈ pulled (E := E) (B := B) f y := by
        filter_upwards [D.isOpen.mem_nhds hx,
          pulled_nearby (E := E) (B := B) f x q hq] with y hy hqy
        exact ⟨hy,hqy⟩
      obtain ⟨T,hT,ho,hxT⟩ := mem_nhds_iff.mp
        (show {y | y ∈ D ∧ q ∈ pulled (E := E) (B := B) f y} ∈ 𝓝 x from he)
      let W : Opens X := ⟨T,ho⟩
      have i : W ≤ D := by
        intro y hy
        exact (hT hy).1
      have v := hev W i q (fun y hy => (hT hy).2)
      exact ((vertical_sections k W (fun y => L y (q y))).mp v x hxT).1
    · apply LinearMap.ext
      intro b
      exact hz x hx b

/-- Evaluation in the imported Čech presentation. -/
theorem old_regular {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D) :
    Cech.Regular (homVertical k) (vertical k) D (evalAt (E := E) q.val) :=
  Cech.onKernel
    (p := homProjection (tangentDf (E := E) (B := B) f))
    (p' := addProjection (tangentDf (E := E) (B := B) f))
    (evalAt (E := E) q.val) (evalAt (E := B) q.val)
    (eval_regular (T := tangentAt k) q)
    (eval_square (tangentDf (E := E) (B := B) f) q.val)

/-- Evaluation on geometric coefficient germs. -/
theorem eval_mem {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D)
    (x : X) (hx : x ∈ D) (g : X → (B →ₗ[ℂ] E)) (hg : g ∈ tensors k x) :
    (fun y => g y (q.val y)) ∈ verts k x := by
  let d := tangentDf (E := E) (B := B) f
  change ∀ᶠ y in 𝓝 x, g ∈ geometricMiddle k y ∧ homProjection d y (g y) = 0 at hg
  change ∀ᶠ y in 𝓝 x, (fun z => g z (q.val z)) ∈ tangent k y ∧
    d y (g y (q.val y)) = 0
  filter_upwards [D.isOpen.mem_nhds hx,hg] with y hy hgy
  exact ⟨hgy.1 q.val (along_inclusion (E := E) (B := B) f y (q.property.1 y hy)),
    DFunLike.congr_fun hgy.2 (q.val y)⟩

def evalCode {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D)
    (p : Code (tensors k) D) : Code (verts k) D where
  rep x y := p.rep x y (q.val y)
  lift x hx := by
    obtain ⟨b,hb⟩ := p.lift x hx
    refine ⟨fun y => b y (q.val y), ?_⟩
    filter_upwards [D.isOpen.mem_nhds hx,hb] with y hy ht
    exact eval_mem k q y hy (p.rep y - b) ht

def evalH {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D) :
    HOne (tensors k) D → HOne (verts k) D := by
  refine Quot.lift (fun p : Code (tensors k) D => clQ (evalCode k q p)) ?_
  intro p r h
  obtain ⟨b,hb⟩ := h
  apply Quot.sound
  refine ⟨fun y => b y (q.val y),?_⟩
  intro x hx
  exact eval_mem k q x hx (r.rep x - p.rep x - b) (hb x hx)

/-- The comparison commutes with the contraction of the Hom bundle.
The evaluated primitives have the evaluated cocycle as their difference. -/
theorem eval_comparison {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D)
    (a : Cech.H1 (homVertical k) D) :
    evalH k q (comparison (compareTensor k) a) =
      comparison (compareVert k) (evaluation k q a) := by
  refine Quot.inductionOn a ?_
  intro c
  let d := Cech.pushCocycle (evalAt (E := E) q.val) (old_regular k q) c
  let t : d.I → X → E := fun i y => freeLift c i y (q.val y)
  have ht : Splits d t := by
    intro i j x hx hi hj
    exact congrArg (fun L : B →ₗ[ℂ] E => L (q.val x))
      (freeLift_diff c i j x hx hi hj)
  change clQ (evalCode k q (encode (compareTensor k) c
      (freeLift c) (freeLift_diff c))) = comparison (compareVert k) (Cech.cl d)
  rw [comparison_rep (compareVert k) d t ht]
  apply code_near (compareVert k)
  intro x hx y hy
  change selected c (freeLift c) x y (q.val y) = selected d t x y
  rw [selected_on c (freeLift c) x hx, selected_on d t x hx] <;> rfl

theorem eval_res {D W : Opens X} (i : W ≤ D)
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D)
    (r : Cech.Sections (alongAt (E := E) (B := B) f) W)
    (h : ∀ x, x ∈ W → q.val x = r.val x) (a : HOne (tensors k) D) :
    resH i (evalH k q a) = evalH k r (resH i a) := by
  refine Quot.inductionOn a ?_
  intro p
  change clQ (trim i (evalCode k q p)) = clQ (evalCode k r (trim i p))
  apply code_near (compareVert k)
  intro x hx y hy
  exact congrArg (fun v => p.rep x y v) (h y hy)

theorem eval_mix {D : Opens X} {a b : X → ℂ}
    (ha : Acts (verts k) D a) (hb : Acts (verts k) D b)
    (p q r : Cech.Sections (alongAt (E := E) (B := B) f) D)
    (h : ∀ x, x ∈ D → r.val x = a x • p.val x + b x • q.val x)
    (u : HOne (tensors k) D) :
    evalH k r u = mixH ha hb (evalH k p u) (evalH k q u) := by
  refine Quot.inductionOn u ?_
  intro t
  change clQ (evalCode k r t) =
    clQ (mixCode ha hb (evalCode k p t) (evalCode k q t))
  apply code_near (compareVert k)
  intro x hx y hy
  change t.rep x y (r.val y) =
    a y • t.rep x y (p.val y) + b y • t.rep x y (q.val y)
  rw [h y hy, map_add, map_smul, map_smul]

/-- A(X), represented by the imported tangent extension cocycle. -/
def atiyah : HOne (tensors k) ⊤ :=
  comparison (compareTensor k) (extensionClass k)

/-- The ordinary connecting class of a section of f*TS. -/
def boundaryClass {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D) : HOne (verts k) D :=
  comparison (compareVert k) (connecting k q)

/-- The sign convention is σ_j − σ_i in both connecting cocycles.
Their values satisfy the actual equation for the kernel of df. -/
theorem lift_sign {D : Opens X}
    (q : Cech.Sections (alongAt (E := E) (B := B) f) D)
    (i j : ι) (x : X) (hi : x ∈ U₀.U i) (hj : x ∈ U₀.U j) :
    (tangentLifts k q).diff.val i j x =
      (k.standardSplitting j ⟨x,hj⟩).val (q.val x) -
      (k.standardSplitting i ⟨x,hi⟩).val (q.val x) ∧
    mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x ((tangentLifts k q).diff.val i j x) = 0 := by
  constructor
  · exact (connecting_entry k q i j x).trans (extension_entry k i j x hi hj (q.val x))
  · change tangentDf (E := E) (B := B) f x
      (chartLift k j x (q.val x) - chartLift k i x (q.val x)) = 0
    rw [map_sub, chartLift_over k j x hj, chartLift_over k i x hi, sub_self]

/-- Pullback of a base field on its intersection with another open. -/
def localPull (V : Opens S) (v : BaseField (B := B) V) (W : Opens S) :
    Cech.Sections (alongAt (E := E) (B := B) f) (inverseOpen hf (V ⊓ W)) := by
  classical
  let D := inverseOpen hf (V ⊓ W)
  let q := pullField hf V v
  refine ⟨fun x => if x ∈ D then q.val x else 0, ?_, ?_⟩
  · intro x hx
    have hV : f x ∈ V := (show f x ∈ V ⊓ W from hx).1
    apply germ_congr (q.property.1 x hV)
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    have hval : (if y ∈ D then q.val y else (0 : B)) = q.val y :=
      ite_eq_left (show y ∈ D from hy)
    exact hval
  · intro x hx
    exact ite_eq_right hx

theorem localPull_apply (V : Opens S) (v : BaseField (B := B) V)
    (W : Opens S) (x : X) (hx : f x ∈ V ⊓ W) :
    (localPull hf V v W).val x = v.val ⟨f x,hx.1⟩ := by
  classical
  change (if x ∈ inverseOpen hf (V ⊓ W) then
    (pullField hf V v).val x else 0) = _
  rw [ite_eq_left (show x ∈ inverseOpen hf (V ⊓ W) from hx),
    pullField_apply hf V v x hx.1]

def evalOver (V : Opens S) (v : BaseField (B := B) V) (W : Opens S)
    (c : HOne (tensors k) (inverseOpen hf W)) :
    HOne (verts k) (inverseOpen hf (V ⊓ W)) :=
  evalH k (localPull hf V v W)
    (resH (inverse_le hf (show V ⊓ W ≤ W from inf_le_right)) c)

def evalLocal (V : Opens S) (v : BaseField (B := B) V)
    {s : S} (hs : s ∈ V) (p : LocalClass hf (tensors k) s) :
    LocalClass hf (verts k) s :=
  ⟨V ⊓ p.dom,⟨hs,p.mem⟩,evalOver hf k V v p.dom p.cls⟩

theorem evalLocal_respects {U V : Opens S} (i : U ≤ V)
    (v : BaseField (B := B) V) (w : BaseField (B := B) U)
    (hv : ∀ t : U, v.val ⟨t.val,i t.property⟩ = w.val t)
    {s : S} (hs : s ∈ U)
    (p q : LocalClass hf (tensors k) s) (h : Restricts hf p q) :
    Restricts hf (evalLocal hf k V v (i hs) p) (evalLocal hf k U w hs q) := by
  obtain ⟨j,hj⟩ := h
  have he : ∀ x, x ∈ inverseOpen hf (U ⊓ q.dom) →
      (localPull hf V v p.dom).val x = (localPull hf U w q.dom).val x := by
    intro x hx
    have hU : f x ∈ U ⊓ q.dom := hx
    have hV : f x ∈ V ⊓ p.dom := ⟨i hU.1,j hU.2⟩
    rw [localPull_apply hf V v p.dom x hV, localPull_apply hf U w q.dom x hU]
    exact hv ⟨f x,hU.1⟩
  refine ⟨inf_le_inf i j,?_⟩
  change resH (inverse_le hf (inf_le_inf i j))
      (evalOver hf k V v p.dom p.cls) = evalOver hf k U w q.dom q.cls
  rw [← hj]
  unfold evalOver
  rw [eval_res k (inverse_le hf (inf_le_inf i j))
    (localPull hf V v p.dom) (localPull hf U w q.dom) he,
    resComp, resComp]

def evalGerm (V : Opens S) (v : BaseField (B := B) V)
    {s : S} (hs : s ∈ V) :
    OneGerm hf (tensors k) s → OneGerm hf (verts k) s :=
  Quot.lift
    (fun p : LocalClass hf (tensors k) s =>
      Quot.mk (Restricts (F := verts k) (s := s) hf) (evalLocal hf k V v hs p))
    (fun p q h => Quot.sound
      (evalLocal_respects hf k (le_refl V) v v (fun _ => rfl) hs p q h))

theorem evalGerm_restrict {U V : Opens S} (i : U ≤ V)
    (v : BaseField (B := B) V) (w : BaseField (B := B) U)
    (hv : ∀ t : U, v.val ⟨t.val,i t.property⟩ = w.val t)
    {s : S} (hs : s ∈ U) (g : OneGerm hf (tensors k) s) :
    evalGerm hf k V v (i hs) g = evalGerm hf k U w hs g := by
  refine Quot.inductionOn g ?_
  intro p
  exact Quot.sound (evalLocal_respects hf k i v w hv hs p p ⟨le_rfl,resSelf p.cls⟩)

/-- Contraction of a global higher direct image section against every
local holomorphic vector field on the base. -/
def projectedValues (b : R1Sections hf (tensors k) ⊤) :
    FieldFamily hf (adaptedTerms k) :=
  fun V v =>
    ⟨fun s => evalGerm hf k V v s.property (b.val ⟨s.val,trivial⟩), by
      intro s
      obtain ⟨W,hW,c,hc⟩ := b.property ⟨s.val,trivial⟩
      refine ⟨V ⊓ W,⟨s.property,hW⟩,evalOver hf k V v W c,?_⟩
      intro t ht
      exact congrArg (evalGerm hf k V v t.property)
        (hc ⟨t.val,trivial⟩ ht.2)⟩

theorem projectedValues_linear (d : R1Sections hf (tensors k) ⊤) :
    SheafLinear hf (adaptedTerms k) (projectedValues hf k d) := by
  constructor
  · intro V U i v w hv
    apply Subtype.ext
    funext s
    exact evalGerm_restrict hf k i v w hv s.property (d.val ⟨s.val,trivial⟩)
  · intro V a b ha hb v w z hz
    apply combination_eq hf (scalarOn hf (adaptedTerms k) (le_refl V) ha)
      (scalarOn hf (adaptedTerms k) (le_refl V) hb)
    intro U j p q hp hq
    apply Subtype.ext
    funext s
    obtain ⟨W,hW,c,hc⟩ := d.property ⟨s.val,trivial⟩
    let L := V ⊓ W
    have hV : s.val ∈ V := j s.property
    have hL : s.val ∈ L := ⟨hV,hW⟩
    have i : L ≤ V := inf_le_left
    let t := fun u : BaseField (B := B) V => evalOver hf k V u W c
    have hu (u : BaseField (B := B) V) :
        (projectedValues hf k d V u).val ⟨s.val,hV⟩ =
          germ hf (verts k) L (t u) hL :=
      congrArg (evalGerm hf k V u hV) (hc ⟨s.val,trivial⟩ hW)
    have ep : germ hf (verts k) L (t v) hL = germ hf (verts k) U p s.property :=
      (hu v).symm.trans (congrArg (fun r : R1Sections hf (verts k) U => r.val s) hp)
    have eq : germ hf (verts k) L (t w) hL = germ hf (verts k) U q s.property :=
      (hu w).symm.trans (congrArg (fun r : R1Sections hf (verts k) U => r.val s) hq)
    have aL := scalarOn hf (adaptedTerms k) i ha
    have bL := scalarOn hf (adaptedTerms k) i hb
    have et : t z = mixH aL bL (t v) (t w) := by
      dsimp only [t,evalOver]
      apply eval_mix k aL bL
      intro x hx
      have hx' : f x ∈ V ⊓ W := hx
      rw [localPull_apply hf V z W x hx', localPull_apply hf V v W x hx',
        localPull_apply hf V w W x hx']
      exact hz ⟨f x,hx'.1⟩
    have e := hu z
    rw [et] at e
    exact e.trans (mix_germs hf aL bL (scalarOn hf (adaptedTerms k) j ha)
      (scalarOn hf (adaptedTerms k) j hb) (t v) (t w) p q hL s.property ep eq)

def projection (b : R1Sections hf (tensors k) ⊤) :
    GlobalForm hf (adaptedTerms k) :=
  ⟨projectedValues hf k b, projectedValues_linear hf k b⟩

/-- The projection-formula contraction on a locally represented class
is induced by evaluation of its coefficient sections. -/
theorem projectedValues_unit (b : R1Sections hf (tensors k) ⊤)
    (V : Opens S) (v : BaseField (B := B) V)
    (c : HOne (tensors k) (inverseOpen hf V))
    (hc : resOne hf (show V ≤ (⊤ : Opens S) from le_top) b =
      eta hf (tensors k) V c) :
    projectedValues hf k b V v = eta hf (verts k) V (evalH k (pullField hf V v) c) := by
  apply Subtype.ext
  funext s
  have hs : b.val ⟨s.val,trivial⟩ = germ hf (tensors k) V c s.property :=
    congrArg (fun g : R1Sections hf (tensors k) V => g.val s) hc
  change evalGerm hf k V v s.property (b.val ⟨s.val,trivial⟩) =
    germ hf (verts k) V (evalH k (pullField hf V v) c) s.property
  rw [hs]
  symm
  apply Quot.sound
  refine ⟨show V ⊓ V ≤ V from inf_le_right,?_⟩
  change resH (inverse_le hf (show V ⊓ V ≤ V from inf_le_right))
      (evalH k (pullField hf V v) c) = evalOver hf k V v V c
  unfold evalOver
  apply eval_res k
  intro x hx
  have hx' : f x ∈ V ⊓ V := hx
  rw [pullField_apply hf V v x hx'.1, localPull_apply hf V v V x hx']

/-- The degree-one Leray edge with its dual-tensor contraction. -/
def rho (a : HOne (tensors k) ⊤) : GlobalForm hf (adaptedTerms k) :=
  projection hf k (edgeOne hf (tensors k) a)

theorem rho_apply (a : HOne (tensors k) ⊤)
    (V : Opens S) (v : BaseField (B := B) V) :
    (rho hf k a).val V v = eta hf (verts k) V
      (evalH k (pullField hf V v) (resH
        (show inverseOpen hf V ≤ (⊤ : Opens X) from le_top) a)) :=
  projectedValues_unit hf k (edgeOne hf (tensors k) a) V v
    (resH (show inverseOpen hf V ≤ (⊤ : Opens X) from le_top) a)
    (edgeOne_restrict hf (tensors k) a V)

/-- Connecting morphism of the direct image tangent sequence. Its
values are the quotient-sheaf images of the ordinary connecting classes. -/
def directBoundary (V : Opens S)
    (q : Cech.Sections (alongAt (E := E) (B := B) f) (inverseOpen hf V)) :
    R1Sections hf (verts k) V :=
  eta hf (verts k) V (boundaryClass k q)

/-- Kodaira–Spencer values obtained independently from the tangent
boundary by pulling back each local holomorphic base vector field. -/
def boundaryValues : FieldFamily hf (adaptedTerms k) :=
  fun V v => directBoundary hf k V (pullField hf V v)

end AdaptedAtlas

section HolomorphicFibration

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ B]
  (surj : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x))

/-- The geometric descriptions specialize to the atlas supplied by the
holomorphic submersion theorem. Holomorphic inverse charts are obtained
from the same construction. -/
theorem submersion_coefficients (D : Opens X) (a : X → E)
    (L : X → (B →ₗ[ℂ] E)) :
    let k := submersionAtlas hf surj
    k.InverseHolomorphic ∧
    ((∀ x, x ∈ D → a ∈ verts k x) ↔
      ∀ x, x ∈ D → FrameGerm E (adaptedTerms k) x a ∧
        mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x (a x) = 0) ∧
    ((∀ x, x ∈ D → L ∈ tensors k x) ↔
      (∀ x, x ∈ D → ∀ b : B,
        mfderiv 𝓘(ℂ,E) 𝓘(ℂ,B) f x (L x b) = 0) ∧
      (∀ W : Opens X, W ≤ D → ∀ q : X → B,
        (∀ x, x ∈ W → q ∈ pulled (E := E) (B := B) f x) →
        ∀ x, x ∈ W → (fun y => L y (q y)) ∈ verts k x)) := by
  exact ⟨submersionAtlas_inverseHolomorphic hf surj,
    vertical_sections (submersionAtlas hf surj) D a,
    tensor_sections (submersionAtlas hf surj) D L⟩

/-- The calculation of Lemma 3.6 on every open V and local field v.
Restriction and evaluation commute with the resolution comparison.
The imported Čech theorem identifies the evaluated differences of
splittings with the connecting cocycle for f*v. -/
theorem extension_pointwise (V : Opens S) (v : BaseField (B := B) V) :
    (rho hf (submersionAtlas hf surj) (atiyah (submersionAtlas hf surj))).val V v =
      boundaryValues hf (submersionAtlas hf surj) V v := by
  rw [rho_apply]
  unfold atiyah
  rw [comparison_res, eval_comparison]
  exact congrArg (fun a : Cech.H1 (vertical (submersionAtlas hf surj)) (inverseOpen hf V) =>
    eta hf (verts (submersionAtlas hf surj)) V
      (comparison (compareVert (submersionAtlas hf surj)) a))
    (evaluation_eq_connecting hf surj V v)

/-- The tangent boundary on local base fields defines the global
O_S-linear morphism TS → R¹f_*T_{X/S}. Its values were defined by the
connecting map. The calculation above supplies their sheaf linearity. -/
def kodairaSpencer : GlobalForm hf (adaptedTerms (submersionAtlas hf surj)) :=
  ⟨boundaryValues hf (submersionAtlas hf surj), by
    let k := submersionAtlas hf surj
    have h : (rho hf k (atiyah k)).val = boundaryValues hf k := by
      funext V v
      exact extension_pointwise hf surj V v
    exact Eq.mp (congrArg (SheafLinear hf (adaptedTerms k)) h)
      (rho hf k (atiyah k)).property⟩

/-- Li–Sheng, Lemma 3.6. The Leray edge sends the extension class of
the holomorphic tangent sequence to the global Kodaira–Spencer class. -/
theorem rho_extension_eq_kodairaSpencer :
    rho hf (submersionAtlas hf surj) (atiyah (submersionAtlas hf surj)) =
      kodairaSpencer hf surj := by
  apply Subtype.ext
  funext V v
  exact extension_pointwise hf surj V v

end HolomorphicFibration

end NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray

end
