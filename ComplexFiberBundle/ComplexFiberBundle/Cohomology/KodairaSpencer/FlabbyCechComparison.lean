import ComplexFiberBundle.Cohomology.KodairaSpencer.KernelCocycleClasses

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

section CechComparison

variable {X A : Type u} [TopologicalSpace X] [AddCommGroup A]
  {F G : Cech.Coeff X A} {D W : Opens X}

def pick (c : Cech.Cocycle F D) (x : X) (hx : x ∈ D) : c.I :=
  Classical.choose (c.cover x hx)

theorem pick_mem (c : Cech.Cocycle F D) (x : X) (hx : x ∈ D) :
    x ∈ c.patch (pick c x hx) := Classical.choose_spec (c.cover x hx)

def Splits (c : Cech.Cocycle F D) (t : c.I → X → A) : Prop :=
  ∀ i j x, x ∈ D → x ∈ c.patch i → x ∈ c.patch j →
    t j x - t i x = c.val i j x

/-- An unrestricted primitive obtained by fixing one patch at each point. -/
def freeLift (c : Cech.Cocycle F D) (i : c.I) (x : X) : A := by
  classical
  exact if hx : x ∈ D then c.val (pick c x hx) i x else 0

theorem freeLift_diff (c : Cech.Cocycle F D) : Splits c (freeLift c) := by
  classical
  intro i j x hx hi hj
  have e (k : c.I) : freeLift c k x = c.val (pick c x hx) k x := by
    simp [freeLift,hx]
  rw [e j,e i]
  have h := c.cycle (pick c x hx) i j x hx (pick_mem c x hx) hi hj
  first
  | rw [← h] <;> abel
  | rw [h] <;> abel

def selected (c : Cech.Cocycle F D) (t : c.I → X → A) (x : X) : X → A := by
  classical
  exact if hx : x ∈ D then t (pick c x hx) else 0

theorem selected_on (c : Cech.Cocycle F D) (t : c.I → X → A)
    (x : X) (hx : x ∈ D) : selected c t x = t (pick c x hx) := by
  classical
  simp [selected,hx]

/-- On a patch the quotient section is represented by its local primitive. -/
theorem primitive_on_patch (cg : CompareGerms F G)
    (c : Cech.Cocycle F D) (t : c.I → X → A)
    (ht : Splits c t) (i : c.I) (x : X) (hx : x ∈ D) (hi : x ∈ c.patch i) :
    selected c t x - t i ∈ G x := by
  rw [selected_on c t x hx]
  let j := pick c x hx
  have hj : x ∈ c.patch j := pick_mem c x hx
  refine cg x (c.val i j) (t j - t i) ?_ ?_
  · filter_upwards [D.isOpen.mem_nhds hx, (c.patch i).isOpen.mem_nhds hi,
      (c.patch j).isOpen.mem_nhds hj] with y hy hyi hyj
    exact c.reg i j y hy hyi hyj
  · filter_upwards [D.isOpen.mem_nhds hx, (c.patch i).isOpen.mem_nhds hi,
      (c.patch j).isOpen.mem_nhds hj] with y hy hyi hyj
    exact (ht i j y hy hyi hyj).symm

/-- Glue the local primitives modulo the geometric coefficient sheaf. -/
def encode (cg : CompareGerms F G) (c : Cech.Cocycle F D)
    (t : c.I → X → A) (ht : Splits c t) : Code G D where
  rep := selected c t
  lift x hx := by
    let i := pick c x hx
    have hi : x ∈ c.patch i := pick_mem c x hx
    refine ⟨t i, ?_⟩
    filter_upwards [D.isOpen.mem_nhds hx, (c.patch i).isOpen.mem_nhds hi]
      with y hy hyi
    exact primitive_on_patch cg c t ht i y hy hyi

/-- The comparison respects refinements and regular coboundaries,
independently of the unrestricted primitives. -/
theorem encode_step (cg : CompareGerms F G)
    (c d : Cech.Cocycle F D) (l : c.I → X → A)
    (m : d.I → X → A) (hl : Splits c l) (hm : Splits d m)
    (h : Cech.Step c d) :
    clQ (encode cg c l hl) = clQ (encode cg d m hm) := by
  classical
  obtain ⟨r,w,hr,hw,he⟩ := h
  have incl (j : d.I) : d.patch j ≤ c.patch (r j) := hr j
  let z : X → A := fun y => if hy : y ∈ D then
    m (pick d y hy) y - l (r (pick d y hy)) y - w (pick d y hy) y else 0
  apply Quot.sound
  refine ⟨z, ?_⟩
  intro x hx
  change selected d m x - selected c l x - z ∈ G x
  rw [selected_on d m x hx, selected_on c l x hx]
  let i := pick c x hx
  let j := pick d x hx
  have hi : x ∈ c.patch i := pick_mem c x hx
  have hj : x ∈ d.patch j := pick_mem d x hx
  refine cg x (c.val i (r j) + w j) (m j - l i - z) ?_ ?_
  · filter_upwards [D.isOpen.mem_nhds hx, (c.patch i).isOpen.mem_nhds hi,
      (d.patch j).isOpen.mem_nhds hj] with y hy yi yj
    exact (F y).add_mem (c.reg i (r j) y hy yi (incl j yj)) (hw j y hy yj)
  · filter_upwards [D.isOpen.mem_nhds hx, (c.patch i).isOpen.mem_nhds hi,
      (d.patch j).isOpen.mem_nhds hj] with y hy yi yj
    let k := pick d y hy
    have hk : y ∈ d.patch k := pick_mem d y hy
    have hz : z y = m k y - l (r k) y - w k y := by
      have hyD : y ∈ D := hy
      simp [z,k,hyD]
    have e : m k y - m j y =
        (l (r k) y - l (r j) y) + (w k y - w j y) := by
      rw [hm j k y hy yj hk, hl (r j) (r k) y hy (incl j yj) (incl k hk),
        he j k y hy yj hk]
    change c.val i (r j) y + w j y = m j y - l i y - z y
    rw [hz, ← hl i (r j) y hy yi (incl j yj),
      ← sub_add_cancel (m k y) (m j y), e]
    abel

def comparison (cg : CompareGerms F G) : Cech.H1 F D → HOne G D :=
  Quot.lift (fun c : Cech.Cocycle F D =>
    clQ (encode cg c (freeLift c) (freeLift_diff c)))
    (fun c d h => encode_step cg c d (freeLift c) (freeLift d)
      (freeLift_diff c) (freeLift_diff d) h)

theorem comparison_rep (cg : CompareGerms F G)
    (c : Cech.Cocycle F D) (l : c.I → X → A) (hl : Splits c l) :
    comparison cg (Cech.cl c) = clQ (encode cg c l hl) := by
  refine encode_step cg c c (freeLift c) l (freeLift_diff c) hl ?_
  refine ⟨fun i => i, fun _ => 0, ?_, ?_, ?_⟩
  · intro i x hx
    exact hx
  · intro i x hx hi
    exact (F x).zero_mem
  · intro i j x hx hi hj
    simp

theorem comparison_res (cg : CompareGerms F G)
    (i : W ≤ D) (a : Cech.H1 F D) :
    resH i (comparison cg a) = comparison cg (Cech.restrict i a) := by
  refine Quot.inductionOn a ?_
  intro c
  have h : Splits (Cech.shrink i c) (freeLift c) := by
    intro j k x hx hj hk
    exact freeLift_diff c j k x (i hx) hj hk
  change clQ (trim i (encode cg c (freeLift c) (freeLift_diff c))) =
    comparison cg (Cech.cl (Cech.shrink i c))
  rw [comparison_rep cg (Cech.shrink i c) (freeLift c) h]
  apply code_near cg
  intro x hx y hy
  change selected c (freeLift c) x y = selected (Cech.shrink i c) (freeLift c) x y
  rw [selected_on c (freeLift c) x (i hx),
    selected_on (Cech.shrink i c) (freeLift c) x hx] <;> rfl

/-- For one coefficient sheaf the comparison is an isomorphism on
classes. Injectivity uses a common refinement. Surjectivity takes the
differences of local representatives of a quotient section. -/
theorem comparison_bijective (cg : CompareGerms F F) :
    Function.Bijective (comparison (D := D) cg) := by
  constructor
  · intro u v
    refine Quot.inductionOn u ?_
    intro c
    refine Quot.inductionOn v ?_
    intro d h
    let l := freeLift c
    let m := freeLift d
    have hl : Splits c l := freeLift_diff c
    have hm : Splits d m := freeLift_diff d
    obtain ⟨z,hz⟩ :=
      (eq_classes (encode cg c l hl) (encode cg d m hm)).mp h
    let e : Cech.Cocycle F D :=
      { I := c.I × d.I
        patch i := c.patch i.1 ⊓ d.patch i.2
        cover x hx := by
          obtain ⟨i,hi⟩ := c.cover x hx
          obtain ⟨j,hj⟩ := d.cover x hx
          exact ⟨(i,j),⟨hi,hj⟩⟩
        val i j := d.val i.2 j.2
        reg i j x hx hi hj := d.reg i.2 j.2 x hx hi.2 hj.2
        cycle i j k x hx hi hj hk := d.cycle i.2 j.2 k.2 x hx hi.2 hj.2 hk.2 }
    have hc : Cech.Step c e := by
      refine ⟨fun i => i.1, fun i => m i.2 - l i.1 - z, ?_, ?_, ?_⟩
      · intro i x hx
        exact hx.1
      · intro i x hx hi
        have h₁ := primitive_on_patch cg c l hl i.1 x hx hi.1
        have h₂ := primitive_on_patch cg d m hm i.2 x hx hi.2
        have h₀ : selected d m x - selected c l x - z ∈ F x := hz x hx
        change m i.2 - l i.1 - z ∈ F x
        rw [show m i.2 - l i.1 - z =
          (selected d m x - selected c l x - z) -
            (selected d m x - m i.2) + (selected c l x - l i.1) by abel]
        exact (F x).add_mem ((F x).sub_mem h₀ h₂) h₁
      · intro i j x hx hi hj
        change d.val i.2 j.2 x = c.val i.1 j.1 x +
          ((m j.2 x - l j.1 x - z x) - (m i.2 x - l i.1 x - z x))
        rw [← hm i.2 j.2 x hx hi.2 hj.2, ← hl i.1 j.1 x hx hi.1 hj.1]
        abel
    have hd : Cech.Step d e := by
      refine ⟨fun i => i.2, fun _ => 0, ?_, ?_, ?_⟩
      · intro i x hx
        exact hx.2
      · intro i x hx hi
        exact (F x).zero_mem
      · intro i j x hx hi hj
        change d.val i.2 j.2 x = d.val i.2 j.2 x + ((0 : A) - 0)
        rw [sub_zero, add_zero]
    exact (Quot.sound hc).trans (Quot.sound hd).symm
  · intro u
    refine Quot.inductionOn u ?_
    intro p
    let b : D → X → A := fun t => Classical.choose (p.lift t.val t.property)
    have patches (t : D) : ∃ U : Opens X, t.val ∈ U ∧
        ∀ y, y ∈ U → p.rep y - b t ∈ F y := by
      have h : {y | p.rep y - b t ∈ F y} ∈ 𝓝 t.val :=
        Classical.choose_spec (p.lift t.val t.property)
      obtain ⟨R,hr,ho,hx⟩ := mem_nhds_iff.mp h
      exact ⟨⟨R,ho⟩,hx,fun _ hy => hr hy⟩
    let U : D → Opens X := fun t => Classical.choose (patches t)
    have hu (t : D) : t.val ∈ U t ∧ ∀ y, y ∈ U t → p.rep y - b t ∈ F y :=
      Classical.choose_spec (patches t)
    let c : Cech.Cocycle F D :=
      { I := ↥D
        patch := U
        cover x hx := ⟨⟨x,hx⟩,(hu ⟨x,hx⟩).1⟩
        val i j x := b j x - b i x
        reg i j y _ hi hj := by
          change b j - b i ∈ F y
          rw [show b j - b i = (p.rep y - b i) - (p.rep y - b j) by abel]
          exact (F y).sub_mem ((hu i).2 y hi) ((hu j).2 y hj)
        cycle i j k x _ _ _ _ := by abel }
    have hs : Splits c b := by
      intro i j x hx hi hj
      rfl
    refine ⟨Cech.cl c,?_⟩
    rw [comparison_rep cg c b hs]
    apply Quot.sound
    refine ⟨0,?_⟩
    intro x hx
    change p.rep x - selected c b x - 0 ∈ F x
    rw [sub_zero, selected_on c b x hx]
    exact (hu (pick c x hx)).2 x (pick_mem c x hx)

def allCovers (cg : CompareGerms F G) : Cech.H1 G D ≃ HOne G D :=
  Equiv.ofBijective (comparison (D := D) (same_germs cg))
    (comparison_bijective (D := D) (same_germs cg))

end CechComparison

section LinearCombinations

variable {X A : Type u} [TopologicalSpace X] [AddCommGroup A] [Module ℂ A]
  {F : Cech.Coeff X A} {D W : Opens X} {a b : X → ℂ}

def Acts (F : Cech.Coeff X A) (D : Opens X) (a : X → ℂ) : Prop :=
  ∀ x, x ∈ D → ∀ t : X → A, t ∈ F x → (fun y => a y • t y) ∈ F x

theorem acts_res (i : W ≤ D) (h : Acts F D a) : Acts F W a :=
  fun x hx => h x (i hx)

def lin (a b : X → ℂ) (p q : X → A) : X → A :=
  fun y => a y • p y + b y • q y

omit [TopologicalSpace X] in
theorem lin_sub (a b : X → ℂ) (p q r s : X → A) :
    lin a b p q - lin a b r s = lin a b (p - r) (q - s) := by
  funext y
  simp only [lin, Pi.sub_apply, smul_sub]
  abel

def mixCode (ha : Acts F D a) (hb : Acts F D b) (p q : Code F D) :
    Code F D where
  rep x := lin a b (p.rep x) (q.rep x)
  lift x hx := by
    obtain ⟨r,hr⟩ := p.lift x hx
    obtain ⟨s,hs⟩ := q.lift x hx
    refine ⟨lin a b r s, ?_⟩
    filter_upwards [D.isOpen.mem_nhds hx, hr, hs] with y hy hyr hys
    rw [lin_sub]
    exact (F y).add_mem (ha y hy _ hyr) (hb y hy _ hys)

theorem mix_congr (ha : Acts F D a) (hb : Acts F D b)
    {p p' q q' : Code F D} (hp : Modulo p p') (hq : Modulo q q') :
    Modulo (mixCode ha hb p q) (mixCode ha hb p' q') := by
  obtain ⟨r,hr⟩ := hp
  obtain ⟨s,hs⟩ := hq
  refine ⟨lin a b r s, ?_⟩
  intro x hx
  change lin a b (p'.rep x) (q'.rep x) - lin a b (p.rep x) (q.rep x) -
    lin a b r s ∈ F x
  rw [lin_sub, lin_sub]
  exact (F x).add_mem (ha x hx _ (hr x hx)) (hb x hx _ (hs x hx))

def mixH (ha : Acts F D a) (hb : Acts F D b) (p q : HOne F D) :
    HOne F D := by
  refine Quot.lift (fun s : Code F D =>
    Quot.lift (fun t : Code F D => clQ (mixCode ha hb s t))
      (fun _ _ e => Quot.sound (mix_congr ha hb (mod_refl s) e)) q) ?_ p
  intro s s' e
  refine Quot.inductionOn q ?_
  intro t
  exact Quot.sound (mix_congr ha hb e (mod_refl t))

theorem res_mix (i : W ≤ D) (ha : Acts F D a) (hb : Acts F D b)
    (ka : Acts F W a) (kb : Acts F W b) (p q : HOne F D) :
    resH i (mixH ha hb p q) = mixH ka kb (resH i p) (resH i q) := by
  refine Quot.inductionOn p ?_
  intro s
  refine Quot.inductionOn q ?_
  intro t
  rfl

end LinearCombinations

variable {X S E B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) 1 X]
  [TopologicalSpace S] [ChartedSpace B S] [IsManifold 𝓘(ℂ,B) 1 S]
  {f : X → S} (hf : MDifferentiable 𝓘(ℂ,E) 𝓘(ℂ,B) f)

theorem inverse_le {U V : Opens S} (i : U ≤ V) :
    inverseOpen hf U ≤ inverseOpen hf V := by
  intro x hx
  change f x ∈ V
  exact i (show f x ∈ U from hx)

end NzLean.HolomorphicConnections.TangentExtensionEvaluation.GeometricLeray
end
