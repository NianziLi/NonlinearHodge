import ComplexFiberBundle.Geometry.HodgeVariation.RelativeOverlap

noncomputable section

open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

variable {D : Parameter} {G Z η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]


variable {B : Type*} [TopologicalSpace B] {M : ComplexBase B}
    {X : B → Type*} [∀ b, TopologicalSpace (X b)]
    {κ μ : Type*}
    {c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ}
    {d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ}

variable (h : Along M c d) {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : D.Pts → B} {V : D.Pts → Type*} [∀ t, TopologicalSpace (V t)]
    {A : ∀ t, Atlas (V t) E (X (p t)) G ι}
    {H : Charts G Z η} {u : D.Pts → FixedTensor ι E Z}

variable (p)
    (f : Frames D V μ Z)

def index (i : κ) (x : Loc D) : μ :=
  Classical.choose (h.cover (p x.2) ((c (p x.2) i).symm x.1))

def moveFrames : Frames D V κ Z where
  domain i x :=
    let j := index h p i x
    let l := lift (coord p c d i j)
    domain p c d i j ∩ l ⁻¹' f.domain j (l x)
  lift i x t z :=
    let j := index h p i x
    let r := coord p c d i j
    f.lift j (lift r x) t (r (z,t))
  coeff i x w :=
    let j := index h p i x
    let r := coord p c d i j
    jacobian r w • f.coeff j (lift r x) (lift r w)

variable {p f}

omit [Group G] in
theorem move_open (hp : M.plots D p)
    (hf : familyIn (D := D) A (fun t => d (p t)) H u f) (i : κ) (x : Loc D) :
    IsOpen ((moveFrames h p f).domain i x) ∧
      (x.1 ∈ (c (p x.2) i).target → x ∈ (moveFrames h p f).domain i x) := by
  let j := index h p i x
  let r := coord p c d i j
  have hj : (c (p x.2) i).symm x.1 ∈ (d (p x.2) j).source :=
    Classical.choose_spec (h.cover (p x.2) _)
  obtain ⟨ho,hm⟩ := hf.1 j (lift r x)
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun hx => ⟨⟨hx,hj⟩,hm ((d _ j).map_source hj)⟩⟩
  intro w hw
  exact inter_mem ((h.isOpen hp i j).mem_nhds hw.1)
    ((lift_cont (h.joint hp hw.1)) (ho.mem_nhds hw.2))

omit [Group G] in
theorem move_inFrame (hp : M.plots D p)
    (hf : familyIn (D := D) A (fun t => d (p t)) H u f)
    (i : κ) (x w : Loc D) (hw : w ∈ (moveFrames h p f).domain i x) :
    inFrame (A w.2) (c (p w.2) i) (u w.2) ((moveFrames h p f).lift i x w.2)
        w.1 ((moveFrames h p f).coeff i x w) ∧
      jointAt ((moveFrames h p f).coeff i x) w := by
  let j := index h p i x
  let r := coord p c d i j
  let σ := f.lift j (lift r x) w.2
  let B := f.coeff j (lift r x)
  let b := p w.2
  have hr : jointAt (D := D) r w := h.joint hp hw.1
  obtain ⟨⟨_,he,hσ,hg⟩,hB⟩ := hf.2.1 j (lift r x) (lift r w) hw.2
  have h₁ := curve_partial hr
  refine ⟨⟨hw.1.1,he.trans ((d b j).left_inv hw.1.2),
    hσ.comp (f := fun z => r (z,w.2)) h₁.continuousAt,?_⟩,weighted hr hB⟩
  intro a ha
  let s := (A w.2).c a ∘ σ
  let g := fun z => r (z,w.2)
  let J := jacobian r w
  obtain ⟨hs,hd⟩ := hg a ha
  have hs' : DifferentiableAt ℝ s (g w.1) := hs
  have hd' : HasFDerivAt g (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) J)) w.1 :=
    h₁.hasFDerivAt.restrictScalars ℝ
  have ht := hs'.hasFDerivAt.comp w.1 hd'
  change DifferentiableAt ℝ (s ∘ g) w.1 ∧ _
  refine ⟨ht.differentiableAt,fun v => ?_⟩
  have hh (v : ℂ) : fderiv ℝ (s ∘ g) w.1 v = fderiv ℝ s (g w.1) (v * J) := by
    rw [ht.fderiv]
    rfl
  change fderiv ℝ (s ∘ g) w.1 (Complex.I * v) =
        (u w.2).J a (s (g w.1)) (fderiv ℝ (s ∘ g) w.1 v) ∧
      (u w.2).Φ a (s (g w.1)) (fderiv ℝ (s ∘ g) w.1 v) = v • J • B (lift r w)
  rw [hh,hh,mul_assoc,← mul_smul]
  exact hd (v * J)

theorem self_along (hc : RelativeCoordinates M c) : Along M c c :=
  ⟨hc.1,hc.2.2.1,hc.2.2.2⟩

omit [Group G] in
theorem move_family (hp : M.plots D p) (hc : RelativeCoordinates M c)
    (hf : familyIn (D := D) A (fun t => d (p t)) H u f) :
    familyIn (D := D) A (fun t => c (p t)) H u (moveFrames h p f) := by
  refine ⟨move_open h hp hf,move_inFrame h hp hf,?_⟩
  intro i x i' y w hw hm hw'
  let j := index h p i x
  let j' := index h p i' y
  let r := coord p c d i j
  let r' := coord p c d i' j'
  let t := coord p c c i i'
  let s := coord p d d j j'
  have h₁ : w ∈ domain p c d i j := hw.1
  have h₂ : w ∈ domain p c c i i' := ⟨hw.1.1,hm⟩
  have h₃ : lift t w ∈ domain p c d i' j' := hw'.1
  have eq (u : Loc D) (hu : u ∈ domain p c d i j) (hu' : u ∈ domain p c c i i') :
      (d (p u.2) j).symm (r u) = (c (p (lift t u).2) i').symm (lift t u).1 :=
    ((d _ j).left_inv hu.2).trans ((c _ i').left_inv hu'.2).symm
  have es (u : Loc D) (hu : u ∈ domain p c d i j) (hu' : u ∈ domain p c c i i') :
      s (lift r u) = r' (lift t u) := congrArg (d (p u.2) j') (eq u hu hu')
  have h₄ : (d (p w.2) j).symm (r w) ∈ (d (p w.2) j').source := by
    rw [eq w h₁ h₂]
    exact h₃.2
  have h₅ : lift s (lift r w) ∈ f.domain j' (lift r' y) := by
    have ht : lift s (lift r w) = lift r' (lift t w) := Prod.ext (es w h₁ h₂) rfl
    rw [ht]
    exact hw'.2
  obtain ⟨g,hg,eg⟩ := hf.2.2 j (lift r x) j' (lift r' y) (lift r w) hw.2 h₄ h₅
  have hr := h.joint hp h₁
  refine ⟨g ∘ lift r,pullGroup hr hg,?_⟩
  filter_upwards [(lift_cont hr).eventually eg,(h.isOpen hp i j).mem_nhds h₁,
    ((self_along hc).isOpen hp i i').mem_nhds h₂] with z hz hz₁ hz₂
  change f.lift j' (lift r' y) z.2 (r' (lift t z)) =
    (A z.2).R (g (lift r z)) (f.lift j (lift r x) z.2 (r z))
  rw [← es z hz₁ hz₂]
  exact hz

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart
end
