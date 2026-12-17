import ComplexFiberBundle.Geometry.HodgeVariation.HiggsFamilyInFrames

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {D R : Parameter}
  {G E Z ι κ η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

/-- Change only the parameter in a relative coordinate. -/
def changeLoc (k : R.Pts → D.Pts) (p : Loc R) : Loc D := (p.1,k p.2)

theorem continuous_changeLoc {k : R.Pts → D.Pts} (hk : ParamHol R D k) :
    Continuous (changeLoc (D := D) (R := R) k) :=
  continuous_fst.prodMk (hk.1.comp continuous_snd)

/-- The local extension of k gives a joint extension on the product
with the curve coordinate, even for singular reduced parameter spaces. -/
theorem jointAt_precomp {k : R.Pts → D.Pts} (hk : ParamHol R D k)
    {v : Loc D → Z} {x : Loc R} (h : jointAt (D := D) v (changeLoc k x)) :
    jointAt (D := R) (v ∘ changeLoc k) x := by
  obtain ⟨f,hf,ef⟩ := h
  obtain ⟨g,hg,eg⟩ := hk.2 x.2
  let L := fun y : ℂ × Coord R.dim => (y.1,g y.2)
  have hL : ∀ᶠ y in 𝓝 (x.1,x.2.val), DifferentiableAt ℂ L y := by
    filter_upwards [continuous_snd.continuousAt.eventually hg] with y hy
    exact differentiableAt_fst.prodMk (hy.comp y differentiableAt_snd)
  have he : L (x.1,x.2.val) = ((changeLoc k x).1,(changeLoc k x).2.val) :=
    Prod.ext rfl eg.self_of_nhds
  rw [← he] at hf
  refine ⟨f ∘ L,?_,?_⟩
  · filter_upwards [hL,hL.self_of_nhds.continuousAt.eventually hf] with y hy hy'
    exact hy'.comp y hy
  · filter_upwards [(continuous_changeLoc hk).continuousAt.eventually ef,
      continuous_snd.continuousAt.eventually eg] with y hy hy'
    change v (changeLoc k y) = f (y.1,g y.2)
    rw [hy']
    exact hy

omit [Group G] in
theorem jointGroupAt_precomp {k : R.Pts → D.Pts} (hk : ParamHol R D k)
    {H : Charts G Z η} {g : Loc D → G} {x : Loc R}
    (h : jointGroupAt (D := D) H g (changeLoc k x)) :
    jointGroupAt (D := R) H (g ∘ changeLoc k) x :=
  ⟨h.1.comp (continuous_changeLoc hk).continuousAt,fun j hj =>
    jointAt_precomp hk (h.2 j hj)⟩

variable {X V : D.Pts → Type*}
  [∀ t, TopologicalSpace (X t)] [∀ t, TopologicalSpace (V t)]

def Frames.precomp (f : Frames D V κ Z) (k : R.Pts → D.Pts) :
    Frames R (fun t => V (k t)) κ Z where
  domain i x := changeLoc k ⁻¹' f.domain i (changeLoc k x)
  lift i x t := f.lift i (changeLoc k x) (k t)
  coeff i x := f.coeff i (changeLoc k x) ∘ changeLoc k

omit [Group G] in
theorem familyIn_precomp (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η)
    (u : D.Pts → FixedTensor ι E Z) (f : Frames D V κ Z)
    (h : familyIn (D := D) A c H u f) (k : R.Pts → D.Pts) (hk : ParamHol R D k) :
    familyIn (D := R) (fun t => A (k t)) (fun t => c (k t)) H
      (fun t => u (k t)) (f.precomp k) := by
  have hc := continuous_changeLoc hk
  refine ⟨?_,?_,?_⟩
  · intro i x
    obtain ⟨ho,hm⟩ := h.1 i (changeLoc k x)
    exact ⟨ho.preimage hc,hm⟩
  · intro i x w hw
    obtain ⟨hσ,hv⟩ := h.2.1 i (changeLoc k x) (changeLoc k w) hw
    exact ⟨hσ,jointAt_precomp hk hv⟩
  · intro i x j y w hw hm ht
    obtain ⟨g,hg,he⟩ := h.2.2 i (changeLoc k x) j (changeLoc k y) (changeLoc k w)
      hw hm ht
    exact ⟨g ∘ changeLoc k,jointGroupAt_precomp hk hg,hc.continuousAt.eventually he⟩

/-- The class of the restricted pair is unchanged by base change.
Reindexing the original local frames witnesses representability. -/
theorem represents_precomp (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : ∀ t, Atlas (V t) E (X t) G ι)
    (c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ) (H : Charts G Z η) (e : η)
    (q : ∀ t, stableClasses (A t) (c t) H e F) (h : represents (D := D) F A c H e q)
    (k : R.Pts → D.Pts) (hk : ParamHol R D k) :
    represents (D := R) F (fun t => A (k t)) (fun t => c (k t)) H e
      (fun t => q (k t)) := by
  obtain ⟨u,hu,f,hf⟩ := h
  exact ⟨fun t => u (k t),fun t => hu (k t),f.precomp k,
    familyIn_precomp A c H (fun t => (u t).val) f hf k hk⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
