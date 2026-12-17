import ComplexFiberBundle.Geometry.HodgeVariation.BlockGluing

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
variable [IsTopologicalGroup G] [Nonempty P] [FiniteDimensional ℝ E]
    {U : Set (Coord n)} {c : Coord n → κ → OpenPartialHomeomorph S ℂ}
    {κ₀ : Type*} {D : Charts S (Fin 2 → ℝ) κ₀}

/-- Joint holomorphic principal frames and relative Higgs coefficients
for a smooth family in the complex coordinates of the configuration space. -/
theorem block_family (pr : Principal A D H) (hg : ComplexSemisimple H e)
    (ho : IsOpen U)
    (hu : ∀ t ∈ U, stablePair A (c t) H e F (u t))
    (hs : ∀ i t, t ∈ U → ∀ p ∈ (A.c i).target,
      ContDiffAt ℝ ∞ (fun q : Coord n × E => (u q.1).J i q.2) (t,p))
    (hj : ∀ i t, t ∈ U → ∀ p ∈ (A.c i).target, ∀ v w,
      fderiv ℝ (fun s => (u s).J i p) t (Complex.I • v) w =
        (u t).J i p (fderiv ℝ (fun s => (u s).J i p) t v w))
    (hp : ∀ i t, t ∈ U → ∀ p ∈ (A.c i).target,
      DifferentiableAt ℝ (fun q : Coord n × E => (u q.1).Φ i q.2) (t,p))
    (hf : ∀ i t, t ∈ U → ∀ p ∈ (A.c i).target, ∀ v w,
      fderiv ℝ (fun s => (u s).Φ i p) t (Complex.I • v) w =
        Complex.I • fderiv ℝ (fun s => (u s).Φ i p) t v w)
    (hc : ∀ i k t, t ∈ U → ∀ p ∈ (A.c i).target, A.π ((A.c i).symm p) ∈ (c t k).source →
      (∀ᶠ q : Coord n × E in 𝓝 (t,p), A.π ((A.c i).symm q.2) ∈ (c q.1 k).source) ∧
      ContDiffAt ℝ ∞ (fun q : Coord n × E => c q.1 k (A.π ((A.c i).symm q.2))) (t,p) ∧
      DifferentiableAt ℂ (fun s => c s k (A.π ((A.c i).symm p))) t)
    (hm : Compatible U c) :
    ∃ fr : Frames (openParam U ho) (fun _ => P) κ Z,
      familyIn (fun _ => A) (fun t => c t.val) H (fun t => u t.val) fr := by
  classical
  let T := openParam U ho
  have aux (k : κ) (x : Loc T) :
      ∃ s : Local A u c k, x.1 ∈ (c x.2.val k).target → ambient T x ∈ s.dom := by
    by_cases hx : x.1 ∈ (c x.2.val k).target
    · let p : ℂ × Coord n := ambient T x
      have ht : p.2 ∈ U := x.2.property
      obtain ⟨σ,hσ⟩ := section_exists (x := p) ho hu hs hj hc k ht hx
      obtain ⟨i,hi⟩ := A.cover (σ p)
      have mem : ∀ᶠ y in 𝓝 p, σ y ∈ (A.c i).source :=
        hσ.self_of_nhds.1.1 ((A.c i).open_source.mem_nhds hi)
      have hu' : ∀ᶠ y in 𝓝 p, y.2 ∈ U := continuousAt_snd (ho.mem_nhds ht)
      obtain ⟨W,hsub,hw,hpw⟩ := mem_nhds_iff.mp (hσ.and (mem.and hu'))
      have atW (y) (hy : y ∈ W) := hsub hy
      refine ⟨⟨W,hw,σ,coeff A u i σ,fun y hy => (atW y hy).1.1,?_,?_⟩,fun _ => hpw⟩
      · intro y hy
        obtain ⟨hi',ht'⟩ := (atW y hy).2
        have hi'' := (A.c i).map_source hi'
        exact coeff_holomorphic (hu _ ht').1
          ((hw.eventually_mem hy).mono fun z hz => (atW z hz).1.1) hi'
          ((hs i _ ht' _ hi'').differentiableAt (by simp)) (hp i _ ht' _ hi'')
          (hf i _ ht' _ hi'')
      · intro y hy
        obtain ⟨⟨ha,hb,hd⟩,hi',ht'⟩ := atW y hy
        exact ha.frame (hu _ ht').1 hi' _ hb hd
    · refine ⟨⟨∅,isOpen_empty,fun _ => Classical.arbitrary P,0,?_,?_,?_⟩,fun h => (hx h).elim⟩
      all_goals simp
  choose f hf' using aux
  exact assemble pr hg ho (fun t ht => (hu t ht).1) hm f hf'

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked.Block
end
