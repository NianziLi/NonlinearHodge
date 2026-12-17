import ComplexFiberBundle.Geometry.HodgeVariation.JointFrameCoordinate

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

structure Along (M : ComplexBase B)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
    (d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ) : Prop where
  cover : ∀ b x, ∃ i, x ∈ (d b i).source
  overlap : ∀ i j, IsOpen {y : B × ℂ | y.2 ∈ (c y.1 i).target ∧
      (c y.1 i).symm y.2 ∈ (d y.1 j).source}
  hol : ∀ b i j (z : Coord (M.dim b) × ℂ),
    z.1 ∈ (M.c b).target →
    z.2 ∈ (c ((M.c b).symm z.1) i).target →
    (c ((M.c b).symm z.1) i).symm z.2 ∈ (d ((M.c b).symm z.1) j).source →
    DifferentiableAt ℂ (fun w : Coord (M.dim b) × ℂ =>
      d ((M.c b).symm w.1) j ((c ((M.c b).symm w.1) i).symm w.2)) z

theorem along_both
    (hc : ∀ b x, ∃ i, x ∈ (c b i).source)
    (hd : ∀ b x, ∃ j, x ∈ (d b j).source)
    (h : RelativeCoordinates M (fun b => Sum.elim (c b) (d b))) :
    Along M c d ∧ Along M d c :=
  ⟨⟨hd,fun i j => h.2.2.1 (.inl i) (.inr j),fun b i j => h.2.2.2 b (.inl i) (.inr j)⟩,
   ⟨hc,fun i j => h.2.2.1 (.inr i) (.inl j),fun b i j => h.2.2.2 b (.inr i) (.inl j)⟩⟩

theorem Along.fixed (h : Along M c d) (b : B) (i : κ) (j : μ) (z : ℂ)
    (hz : z ∈ (c b i).target) (hj : (c b i).symm z ∈ (d b j).source) :
    DifferentiableAt ℂ ((d b j) ∘ (c b i).symm) z := by
  let e := M.c b
  have he : e.symm (e b) = b := e.left_inv (M.mem b)
  have hf := h.hol b i j (e b,z) (e.map_source (M.mem b))
    (by change z ∈ (c (e.symm (e b)) i).target; rwa [he])
    (by change (c (e.symm (e b)) i).symm z ∈ (d (e.symm (e b)) j).source; rwa [he])
  have hg := hf.comp z (f := fun w : ℂ => (e b,w))
    ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (congrArg (fun b' => DifferentiableAt ℂ ((d b' j) ∘ (c b' i).symm) z) he).mp hg

variable {p : D.Pts → B}

def domain (p : D.Pts → B)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
    (d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ) (i : κ) (j : μ) : Set (Loc D) :=
  {w | w.1 ∈ (c (p w.2) i).target ∧
    (c (p w.2) i).symm w.1 ∈ (d (p w.2) j).source}

def coord (p : D.Pts → B)
    (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
    (d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ) (i : κ) (j : μ) (w : Loc D) : ℂ :=
  d (p w.2) j ((c (p w.2) i).symm w.1)

theorem Along.isOpen (h : Along M c d) (hp : M.plots D p) (i : κ) (j : μ) :
    IsOpen (domain p c d i j) :=
  (h.overlap i j).preimage ((hp.1.comp continuous_snd).prodMk continuous_fst)

theorem Along.joint (h : Along M c d) (hp : M.plots D p)
    {i : κ} {j : μ} {w : Loc D} (hw : w ∈ domain p c d i j) :
    jointAt (D := D) (coord p c d i j) w := by
  let b := p w.2
  let e := M.c b
  obtain ⟨g,hg,eg⟩ := hp.2 w.2 b (M.mem b)
  let L := fun z : ℂ × Coord D.dim => (g z.2,z.1)
  let f := fun y : Coord (M.dim b) × ℂ =>
    d (e.symm y.1) j ((c (e.symm y.1) i).symm y.2)
  have hL : ∀ᶠ z in 𝓝 (w.1,w.2.val), DifferentiableAt ℂ L z := by
    filter_upwards [continuous_snd.continuousAt.eventually hg] with z hz
    exact (hz.comp z differentiableAt_snd).prodMk differentiableAt_fst
  have he : e.symm (g w.2.val) = b := by rw [eg.self_of_nhds]; exact e.left_inv (M.mem b)
  have hm : g w.2.val ∈ e.target := by rw [eg.self_of_nhds]; exact e.map_source (M.mem b)
  have ht : Tendsto (fun z : ℂ × Coord D.dim => (e.symm (g z.2),z.1))
      (𝓝 (w.1,w.2.val)) (𝓝 (b,w.1)) := by
    have t : Tendsto e.symm (𝓝 (g w.2.val)) (𝓝 b) := by
      simpa only [he] using (e.symm.continuousAt hm).tendsto
    exact (t.comp (hg.self_of_nhds.continuousAt.tendsto.comp continuous_snd.continuousAt.tendsto))
        |>.prodMk_nhds continuous_fst.continuousAt.tendsto
  refine ⟨f ∘ L,?_,?_⟩
  · filter_upwards [hL,ht.eventually ((h.overlap i j).eventually_mem
      (show (b,w.1) ∈ _ from hw)),continuous_snd.continuousAt.eventually
        (hg.self_of_nhds.continuousAt.eventually (e.open_target.eventually_mem hm))]
        with z hz h₁ h₂
    exact (h.hol b i j (L z) h₂ h₁.1 h₁.2).comp z hz
  filter_upwards [continuous_snd.continuousAt.eventually eg,continuous_snd.continuousAt.eventually
      (hp.1.continuousAt.eventually (e.open_source.eventually_mem (M.mem b)))] with z hz h₁
  have hm' : e.symm (g z.2.val) = p z.2 := by rw [hz];exact e.left_inv h₁
  exact congrArg (fun b' => d b' j ((c b' i).symm z.1)) hm'.symm

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Rechart
end
