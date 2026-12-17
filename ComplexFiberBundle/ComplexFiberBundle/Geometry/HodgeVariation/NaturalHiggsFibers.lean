import ComplexFiberBundle.Geometry.HodgeVariation.RelativeHiggsCharts
import ComplexFiberBundle.Geometry.HodgeVariation.ChartGraphEquivalence

noncomputable section
open Set Filter
open scoped Topology ContDiff
open ComplexFiberBundle.Geometry.HodgeVariation.DeRhamCharts
namespace ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000
set_option maxSynthPendingDepth 6

variable {G E Z ι κ η : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {B Δ : Type*} [TopologicalSpace B]
  {X : B → Type*} [∀ b, TopologicalSpace (X b)]
  {V : Δ → B → Type*} [∀ d b, TopologicalSpace (V d b)]
  (A : ∀ d b, Atlas (V d b) E (X b) G ι)
  (c : ∀ b, κ → OpenPartialHomeomorph (X b) ℂ)
  (H : Charts G Z η) (e : η) (M : ComplexBase B)

local notation "F₀" => (ℂ × Z)

/-- Natural identification of the analytic fibers of the given relative
moduli space with the moduli spaces of the individual curves. This is
stated before any change of curve coordinates, simultaneously for all
the actual bundle representatives. -/
def NaturalFibers : Prop :=
  ∀ b, inducedPlots (totalPlots A c H e M) (insert A c H e b) = atPlots A c H e b

/-- A fixed-curve analytic family gives an analytic family in the
relative space, including locally constant changes of its bundle type. -/
theorem fixed_union_to_total (b : B) (T : Parameter) (q : T.Pts → AtBase A c H e b)
    (hq : atPlots A c H e b T q) :
    totalPlots A c H e M T (fun t => insert A c H e b (q t)) :=
  sumPlots.map (fun d => onFiber F₀ (A d) c H e b)
    (fun d => fixed_to_total F₀ (A d) c H e M b) hq

/-- The other direction is exactly the fixed-fiber condition of the
original relative fibration, applied on each representative. -/
theorem naturalFibers_iff :
    NaturalFibers A c H e M ↔
    ∀ (d : Δ) (b : B) (T : Parameter) (q : T.Pts → GoodFiber F₀ (A d b) (c b) H e),
      smoothPlots F₀ (A d) c H e M T (fun t => ⟨b,q t⟩) →
        fiberPlots F₀ (A d b) (c b) H e T q := by
  let r := fun d => smoothPlots F₀ (A d) c H e M
  have hr (d : Δ) : ParamStable (r d) := Unramified.stable_subplots _ _
  constructor
  · intro h d b T q hq
    let s := fun i => fiberPlots F₀ (A i b) (c b) H e
    have hs (i : Δ) : Descent.ReducedSpace (s i) :=
      (fixed_descent F₀ (A i b) (c b) H e).2
    apply (sumPlots.mk_iff (r := s) (fun i => (hs i).1) (hs d).2.1 T q).mp
    change atPlots A c H e b T (fun t => ⟨d,q t⟩)
    rw [← h b]
    exact sumPlots.mk (r := r) (hr d) hq
  · intro h b
    funext T q
    apply propext
    refine ⟨fun hq => ?_,fixed_union_to_total A c H e M b T q⟩
    intro x
    obtain ⟨W,hW,hx,d,v,hv,he⟩ := hq x
    have hd (t : (paramPart T W hW).Pts) : (q (pin T W hW t)).1 = d :=
      congrArg Sigma.fst (he t)
    have hu₀ (t : (paramPart T W hW).Pts) :
        ∃ u, q (pin T W hW t) = ⟨d,u⟩ := by
      have hdt := hd t
      generalize q (pin T W hW t) = y at *
      obtain ⟨d',z⟩ := y
      change d' = d at hdt
      subst d'
      exact ⟨z,rfl⟩
    choose u hu using hu₀
    refine ⟨W,hW,hx,d,u,h d b _ _ ?_,hu⟩
    have he' : v = fun t => ⟨b,u t⟩ := by
      funext t
      have hvt : insert A c H e b (q (pin T W hW t)) = ⟨d,v t⟩ := he t
      rw [hu] at hvt
      exact eq_of_heq (Sigma.mk.inj hvt.symm).2
    rw [he'] at hv
    exact hv

variable {μ : Type*} {d : ∀ b, μ → OpenPartialHomeomorph (X b) ℂ}

theorem NaturalFibers.rechart (hc : Rechart.Change M c d)
    (hf : NaturalFibers A c H e M) :
    NaturalFibers A d H e M := by
  apply (naturalFibers_iff A d H e M).mpr
  intro i b T q hq
  let K := hc.goodFiber F₀ (A i b) H e
  have hh := hc.symm.regular_hol F₀ (A i) H e T _ hq
  have hv := (naturalFibers_iff A c H e M).mp hf i b T (K.symm ∘ q) hh
  have hu := hc.good_map F₀ (A i b) H e T _ hv
  change fiberPlots F₀ (A i b) (d b) H e T (fun t => K (K.symm (q t))) at hu
  simpa only [Equiv.apply_symm_apply] using hu

end ComplexFiberBundle.Geometry.HodgeVariation.OrbitDefect.Marked
end
