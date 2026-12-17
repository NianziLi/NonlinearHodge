import ComplexFiberBundle.Geometry.HodgeVariation.BlockFrame
import ComplexFiberBundle.Geometry.HodgeVariation.BlockDivision
import ComplexFiberBundle.Geometry.HodgeVariation.RelativeFormHolomorphic
import ComplexFiberBundle.Geometry.HodgeVariation.SliceBlockSection

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {n : ℕ} {G E P S ι κ η Z F : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace P] [TopologicalSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]


variable {A : Atlas P E S G ι} {u : Coord n → FixedTensor ι E Z}
    {σ : ℂ × Coord n → P} {x : ℂ × Coord n}
    {H : Charts G Z η} {e : η}


open FamilyParam
variable {U : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}
  {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

def move (c : Coord n → κ → OpenPartialHomeomorph S ℂ) (k l : κ)
    (y : ℂ × Coord n) := c y.2 l ((c y.2 k).symm y.1)

def Compatible (U : Set (Coord n)) (c : Coord n → κ → OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ k l (y : ℂ × Coord n), y.2 ∈ U → y.1 ∈ (c y.2 k).target →
    (c y.2 k).symm y.1 ∈ (c y.2 l).source →
    (∀ᶠ z in 𝓝 y, (c z.2 k).symm z.1 ∈ (c z.2 l).source) ∧
    (∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (move c k l) z) ∧
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℂ (move c k l) z

structure Local (A : Atlas P E S G ι) (u : Coord n → FixedTensor ι E Z)
    (c : Coord n → κ → OpenPartialHomeomorph S ℂ) (k : κ) where
  dom : Set (ℂ × Coord n)
  op : IsOpen dom
  σ : ℂ × Coord n → P
  b : ℂ × Coord n → Z
  sec : ∀ y ∈ dom, SectionAt A u σ y
  hol : ∀ y ∈ dom, DifferentiableAt ℂ b y
  frame : ∀ y ∈ dom, inFrame A (c y.2 k) (u y.2) (fun z => σ (z,y.2)) y.1 (b y)

variable [IsTopologicalGroup G]

theorem change_frame (pr : Principal A D H) (hg : ComplexSemisimple H e)
    (ho : IsOpen U) (h : ∀ t ∈ U, fixedPair A H e F (u t))
    (hm : Compatible U c) {k l : κ} (s : Local A u c k) (t : Local A u c l)
    (hx : x.2 ∈ U) (hs : x ∈ s.dom) (hl : (c x.2 k).symm x.1 ∈ (c x.2 l).source)
    (ht : (move c k l x,x.2) ∈ t.dom) :
    ∃ g : ℂ × Coord n → G, (∀ᶠ y in 𝓝 x,
        t.σ (move c k l y,y.2) = A.R (g y) (s.σ y)) ∧
      ∀ᶠ y in 𝓝 x, ContinuousAt g y ∧
        ∀ i, g y ∈ (H.c i).source → DifferentiableAt ℂ (H.c i ∘ g) y := by
  obtain ⟨hm',hm₁,hm₂⟩ := hm k l x hx (s.frame x hs).1 hl
  have hU : ∀ᶠ y in 𝓝 x, y.2 ∈ U := continuousAt_snd (ho.mem_nhds hx)
  have hr : ∀ᶠ y in 𝓝 x, (move c k l y,y.2) ∈ t.dom :=
    (hm₁.self_of_nhds.continuousAt.prodMk continuousAt_snd) (t.op.mem_nhds ht)
  apply division (u := u) pr hg (F := F)
    (σ := s.σ) (τ := fun y => t.σ (move c k l y,y.2))
  · exact hU.mono fun y hy => h y.2 hy
  · exact (s.op.eventually_mem hs).mono s.sec
  · filter_upwards [hr,hm₁,hm₂.eventually_nhds] with y hy hd ha
    exact (t.sec _ hy).precomp _ ha hd rfl
  · filter_upwards [s.op.mem_nhds hs,hr,hm'] with y hy hy' hm''
    have e₁ : A.π (s.σ y) = (c y.2 k).symm y.1 := (s.frame y hy).2.1
    have e₂ : A.π (t.σ (move c k l y,y.2)) =
        (c y.2 l).symm (move c k l y) := (t.frame _ hy').2.1
    exact e₁.trans (((c y.2 l).left_inv hm'').symm.trans e₂.symm)

def ambient (D : Parameter) (x : Loc D) : ℂ × Coord D.dim := (x.1,x.2.val)

lemma ambient_continuous (D : Parameter) :
    Continuous (ambient D) :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem assemble (pr : Principal A D H) (hg : ComplexSemisimple H e)
    (ho : IsOpen U) (h : ∀ t ∈ U, fixedPair A H e F (u t))
    (hm : Compatible U c)
    (f : ∀ k, Loc (openParam U ho) → Local A u c k)
    (hf : ∀ k (x : Loc (openParam U ho)), x.1 ∈ (c x.2.val k).target →
      ambient (openParam U ho) x ∈ (f k x).dom) :
    ∃ fr : Frames (openParam U ho) (fun _ => P) κ Z,
      familyIn (fun _ => A) (fun t => c t.val) H (fun t => u t.val) fr := by
  let T := openParam U ho
  let d := ambient T
  have cd := ambient_continuous T
  let r : Frames T (fun _ => P) κ Z := {
    domain := fun k x => d ⁻¹' (f k x).dom
    lift := fun k x t z => (f k x).σ (z,t.val)
    coeff := fun k x w => (f k x).b (d w) }
  refine ⟨r,fun k x => ⟨(f k x).op.preimage cd,hf k x⟩,?_,?_⟩
  · intro k x w hw
    refine ⟨(f k x).frame _ hw,(f k x).b,?_,Eventually.of_forall fun _ => rfl⟩
    exact ((f k x).op.eventually_mem hw).mono (f k x).hol
  · intro k x l y w hs hl ht
    obtain ⟨g,he,ha⟩ := change_frame (x := d w) pr hg ho h hm (f k x) (f l y)
      w.2.property hs hl ht
    refine ⟨g ∘ d,⟨ha.self_of_nhds.1.comp (cd.continuousAt),?_⟩,cd.continuousAt.eventually he⟩
    intro j hj
    refine ⟨H.c j ∘ g,?_,Eventually.of_forall fun _ => rfl⟩
    filter_upwards [ha,ha.self_of_nhds.1 ((H.c j).open_source.mem_nhds hj)] with z hz hmem
    exact hz.2 j hmem

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
