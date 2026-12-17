import ComplexFiberBundle.Geometry.HodgeVariation.ModelEquivariantFrames
import ComplexFiberBundle.Geometry.HodgeVariation.ComparisonReadGauge

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect
open ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E E' Z F F' ι ν κ η : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {H : Charts G Z η} {e : η}

namespace ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

variable {P Q R S E'' F'' ξ κ' κ'' : Type*}
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace S]
    [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [NormedAddCommGroup F''] [NormedSpace ℂ F'']
    {A : Atlas P E S G ι} {B : Atlas Q E' S G ν} {C : Atlas R E'' S G ξ}
    {c : κ → OpenPartialHomeomorph S ℂ} {c' : κ' → OpenPartialHomeomorph S ℂ}
    {c'' : κ'' → OpenPartialHomeomorph S ℂ}
    {x : stableClasses A c H e F} {y : stableClasses B c' H e F'}
    {z : stableClasses C c'' H e F''}

theorem Same.symm (h : Same x y) : Same y x := by
  obtain ⟨u,v,hu,hv,hg⟩ := h
  exact ⟨v,u,hv,hu,hg.symm⟩

/-- The two choices of the middle representative are related by an actual
gauge because they have the same class in the middle atlas. -/
theorem Same.trans (h : Same x y) (k : Same y z) : Same x z := by
  obtain ⟨u,v,hu,hv,hg⟩ := h
  obtain ⟨v',w,hv',hw,hk⟩ := k
  have hm := (same_iff v v').mp (hv.trans hv'.symm)
  exact ⟨u,w,hu,hw,hg.trans (hm.trans hk)⟩

end ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts.DifferentialModuli.Comparison.Isom

namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

variable {D : Parameter} {X V V' : D.Pts → Type*}
    [∀ t, TopologicalSpace (X t)] [∀ t, TopologicalSpace (V t)]
    [∀ t, TopologicalSpace (V' t)]
    {A : ∀ t, Atlas (V t) E (X t) G ι}
    {B : ∀ t, Atlas (V' t) E' (X t) G ν}
    {c : ∀ t, κ → OpenPartialHomeomorph (X t) ℂ}
    {q : ∀ t, stableClasses (A t) (c t) H e F}
    {q' : ∀ t, stableClasses (B t) (c t) H e F'}

omit [Group G] in
/-- Both the curves and the principal bundle spaces may depend on the
parameter. Transporting sections pointwise leaves the holomorphic Higgs
coefficients, their domains and the group transition functions unchanged. -/
theorem familyIn_gauge {u : D.Pts → FixedTensor ι E Z}
    {v : D.Pts → FixedTensor ν E' Z}
    (h : ∀ t, Isom.gauge (A t) (B t) (u t) (v t))
    {f : Frames D V κ Z} (hf : familyIn A c H u f) :
    ∃ f' : Frames D V' κ Z, f'.domain = f.domain ∧ f'.coeff = f.coeff ∧
      familyIn B c H v f' := by
  choose r hp hr ht _ using h
  let f' : Frames D V' κ Z :=
    ⟨f.domain,fun i x t => r t ∘ f.lift i x t,f.coeff⟩
  refine ⟨f',rfl,rfl,hf.1,?_,?_⟩
  · intro i x w hw
    obtain ⟨hs,hc⟩ := hf.2.1 i x w hw
    exact ⟨inFrame_model (hp w.2) (ht w.2) hs,hc⟩
  · intro i x j y w hw hm hw'
    obtain ⟨l,hl,he⟩ := hf.2.2 i x j y w hw hm hw'
    refine ⟨l,hl,?_⟩
    filter_upwards [he] with p h₁
    exact (congrArg (r p.2) h₁).trans (hr p.2 _ _)

/-- A family of stable classes can be read in any other principal
presentation related by pointwise gauge on the same curve charts. -/
theorem represents_of_same (h : ∀ t, Isom.Same (q t) (q' t))
    (hq : represents (D := D) F A c H e q) :
    represents (D := D) F' B c H e q' := by
  obtain ⟨u,hu,f,hf⟩ := hq
  choose v hv using fun t => Quot.exists_rep (q' t)
  have hg (t) : Isom.gauge (A t) (B t) (u t).val (v t).val := by
    apply (Isom.same_mk (u t) (v t)).mp
    rw [hu t,hv t]
    exact h t
  obtain ⟨f',_,_,hf'⟩ := familyIn_gauge hg hf
  exact ⟨v,hv,f',hf'⟩

theorem represents_iff_same (h : ∀ t, Isom.Same (q t) (q' t)) :
    represents (D := D) F A c H e q ↔ represents (D := D) F' B c H e q' :=
  ⟨represents_of_same h,represents_of_same fun t => (h t).symm⟩

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
