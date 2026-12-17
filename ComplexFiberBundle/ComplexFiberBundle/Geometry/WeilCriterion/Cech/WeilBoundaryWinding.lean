import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilClutchingCharacters
import ComplexFiberBundle.Geometry.WeilCriterion.Cech.WeilLineLogarithms

/-! # Winding and logarithmic jumps along a clutching boundary

Use the orientation of the given loop. A jump is the outgoing value of
the old branch minus the incoming value of the next branch, in units of
`2πi`. The last jump compares the terminal value to the initial one.
-/

noncomputable section

open Set Topology ContinuousMonoidHom

namespace NonlinearHodge.PaperGeometry.Weil

variable {b : ℂˣ} (t : Path b b)

/-- A subdivision with `n+1` closed intervals, each equipped with its
own continuous logarithm of the boundary transition. Only the indicated
finite ranges of `point` and `log` are used. -/
structure BoundaryLogs where
  n : ℕ
  point : ℕ → unitInterval
  first : point 0 = 0
  last : point (n + 1) = 1
  ordered (i : ℕ) : i ≤ n → point i ≤ point (i + 1)
  log : ℕ → unitInterval → ℂ
  cont (i : ℕ) : i ≤ n → ContinuousOn (log i) (Icc (point i) (point (i + 1)))
  exp_log (i : ℕ) : i ≤ n → ∀ s ∈ Icc (point i) (point (i + 1)),
    Complex.exp (log i s) = t s

namespace BoundaryLogs

variable {t} (A : BoundaryLogs t)

private def period : ℂ := 2 * Real.pi * Complex.I

private theorem exists_jump {z w : ℂ} (h : Complex.exp z = Complex.exp w) :
    ∃ k : ℤ, z - w = k * period := by
  apply Complex.exp_eq_one_iff.mp
  rw [Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]

private theorem seam (i : ℕ) (hi : i < A.n) :
    Complex.exp (A.log i (A.point (i + 1))) =
      Complex.exp (A.log (i + 1) (A.point (i + 1))) := by
  rw [A.exp_log i hi.le _ (right_mem_Icc.mpr (A.ordered i hi.le)),
    A.exp_log (i + 1) hi _ (left_mem_Icc.mpr (A.ordered (i + 1) hi))]

private theorem closing :
    Complex.exp (A.log A.n 1) = Complex.exp (A.log 0 0) := by
  have he := A.exp_log A.n le_rfl _ (right_mem_Icc.mpr (A.ordered A.n le_rfl))
  have hs := A.exp_log 0 (Nat.zero_le _) _ (left_mem_Icc.mpr (A.ordered 0 (Nat.zero_le _)))
  rw [A.last, t.target] at he
  rw [A.first, t.source] at hs
  exact he.trans hs.symm

/-- The integral logarithmic jump at an internal seam. -/
def jump (i : ℕ) : ℤ :=
  if h : i < A.n then (exists_jump (A.seam i h)).choose else 0

/-- The integral jump at the seam joining the two ends of the parameter interval. -/
def closingJump : ℤ := (exists_jump A.closing).choose

theorem jump_spec (i : ℕ) (hi : i < A.n) :
    A.log i (A.point (i + 1)) - A.log (i + 1) (A.point (i + 1)) =
      A.jump i * (2 * Real.pi * Complex.I : ℂ) := by
  rw [jump, dif_pos hi]
  exact (exists_jump (A.seam i hi)).choose_spec

theorem closingJump_spec :
    A.log A.n 1 - A.log 0 0 = A.closingJump * (2 * Real.pi * Complex.I : ℂ) :=
  (exists_jump A.closing).choose_spec

/-- Sum of all seam jumps, including the closing one. -/
def jumpSum : ℤ := (∑ i ∈ Finset.range A.n, A.jump i) + A.closingJump

/-- On each interval a global lift and a local branch differ by a
constant, by uniqueness of lifting for the exponential covering. -/
private theorem offset_constant (u : unitInterval → ℂ) (hu : Continuous u)
    (hp : ∀ s, Complex.exp (u s) = (t s : ℂ) * (b : ℂ)⁻¹)
    (i : ℕ) (hi : i ≤ A.n) :
    u (A.point (i + 1)) - A.log i (A.point (i + 1)) =
      u (A.point i) - A.log i (A.point i) := by
  let g := fun s => Multiplicative.ofAdd (u s - A.log i s)
  have hg : ContinuousOn g (Icc (A.point i) (A.point (i + 1))) :=
    hu.continuousOn.sub (A.cont i hi)
  have h (s) (hs : s ∈ Icc (A.point i) (A.point (i + 1))) :
      complexExponentialCover (g s) = b⁻¹ := by
    apply Units.ext
    rw [Units.val_inv_eq_inv_val]
    change Complex.exp (u s - A.log i s) = (b : ℂ)⁻¹
    rw [Complex.exp_sub, hp, A.exp_log i hi s hs, mul_comm, mul_div_cancel_right₀ _ (t s).ne_zero]
  have seg : IsPreconnected (Icc (A.point i) (A.point (i + 1))) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [Set.image_subtype_val_Icc]
    exact isPreconnected_Icc
  exact complexExponentialCover_covering.constOn_of_comp seg hg
    (fun s hs r hr => (h s hs).trans (h r hr).symm)
    (right_mem_Icc.mpr (A.ordered i hi)) (left_mem_Icc.mpr (A.ordered i hi))

private theorem endpoint (u : unitInterval → ℂ) (hu : Continuous u)
    (hp : ∀ s, Complex.exp (u s) = (t s : ℂ) * (b : ℂ)⁻¹) (hz : u 0 = 0) :
    u 1 = A.jumpSum * (2 * Real.pi * Complex.I : ℂ) := by
  let f (i : ℕ) := u (A.point i) - A.log i (A.point i)
  have hj (i : ℕ) (hi : i < A.n) : (A.jump i : ℂ) * (2 * Real.pi * Complex.I) =
      f (i + 1) - f i := by
    dsimp [f]
    rw [← A.jump_spec i hi, ← A.offset_constant u hu hp i hi.le]
    abel
  have hsum : (∑ i ∈ Finset.range A.n, (A.jump i : ℂ) * (2 * Real.pi * Complex.I)) =
      f A.n - f 0 := by
    rw [← Finset.sum_range_sub f]
    exact Finset.sum_congr rfl (fun i hi => hj i (Finset.mem_range.mp hi))
  rw [jumpSum, Int.cast_add, add_mul, Int.cast_sum, Finset.sum_mul, hsum,
    ← A.closingJump_spec]
  dsimp [f]
  rw [← A.offset_constant u hu hp A.n le_rfl, A.last, A.first, hz]
  abel

/-- The sum of jumps is the winding number defined by the fundamental
group of the complex units. No compatibility of adjacent branches is
assumed, even when the loop is based away from the identity. -/
theorem lineClutchingDegree_eq_jumpSum : lineClutchingDegree t = A.jumpSum := by
  let a : Suspension.CoverFiber complexExponentialCover 1 :=
    ⟨1, complexExponentialCover.map_one⟩
  let γ := basedClutchingLoop t
  let η := Suspension.coverLift complexExponentialCover_covering γ a
  let u := fun s => Multiplicative.toAdd (η s)
  have hp (s) : Complex.exp (u s) = (t s : ℂ) * (b : ℂ)⁻¹ :=
    by
      rw [← Units.val_inv_eq_inv_val]
      exact congrArg (fun z : ℂˣ => (z : ℂ))
        (Suspension.projects_coverLift complexExponentialCover_covering γ a s)
  apply complexUnitsWinding_fromPath γ
  change Multiplicative.toAdd (Suspension.coverEndpoint complexExponentialCover_covering γ a).val =
    A.jumpSum * (2 * Real.pi * Complex.I : ℂ)
  exact (congrArg Multiplicative.toAdd η.target).symm.trans (A.endpoint u η.continuous hp
    (congrArg Multiplicative.toAdd η.source))

/-- In particular the sum is independent of the subdivision and branches. -/
theorem jumpSum_eq (B : BoundaryLogs t) : A.jumpSum = B.jumpSum :=
  A.lineClutchingDegree_eq_jumpSum.symm.trans B.lineClutchingDegree_eq_jumpSum

end BoundaryLogs

namespace LineTransitionLogs

variable {S E ι κ : Type*} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E S] {U : ι → TopologicalSpace.Opens S}
  (A : LineTransitionLogs (E := E) U) {x : S} (ξ : Path x x)

/-- One inner chart and a family of outer charts covering the boundary.
The `adjust` functions express the outer frames in a common frame along
the loop, in logarithmic coordinates. For restrictions of a single
outer frame, they may all be zero if the mutual logarithms are zero. -/
structure BoundaryFrame (t : Path b b) (κ : Type*) where
  inner : ι
  outer : κ → ι
  inside (s) : ξ s ∈ U inner
  covers (s) : ∃ j, ξ s ∈ U (outer j)
  adjust : κ → S → ℂ
  cont (j) : ContinuousOn (adjust j) ↑(U (outer j))
  overlap (j k : κ) (s) : ξ s ∈ U (outer j) → ξ s ∈ U (outer k) →
    A.log (outer j) (outer k) (ξ s) = adjust j (ξ s) - adjust k (ξ s)
  transition (j : κ) (s) : ξ s ∈ U (outer j) →
    (A.transition inner (outer j) (ξ s) : ℂ) * Complex.exp (adjust j (ξ s)) = t s

namespace BoundaryFrame

variable {A ξ t} (F : A.BoundaryFrame ξ t κ)

/-- A finite subdivision subordinate to the outer charts. -/
structure Subdivision where
  n : ℕ
  point : ℕ → unitInterval
  first : point 0 = 0
  last : point (n + 1) = 1
  ordered (i : ℕ) : i ≤ n → point i ≤ point (i + 1)
  chart : ℕ → κ
  sub (i : ℕ) : i ≤ n → ∀ s ∈ Icc (point i) (point (i + 1)), ξ s ∈ U (F.outer (chart i))

theorem exists_subdivision : Nonempty F.Subdivision := by
  obtain ⟨p, h₀, mono, ⟨n,last⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun j => ξ ⁻¹' (U (F.outer j) : Set S))
      (fun j => (U (F.outer j)).isOpen.preimage ξ.continuous)
      (fun s _ => mem_iUnion.mpr (F.covers s))
  choose chart hchart using sub
  exact ⟨⟨n, p, h₀, last (n + 1) n.le_succ, fun i _ => mono i.le_succ, chart,
    fun i _ _ hs => hchart i hs⟩⟩

namespace Subdivision

variable {F} (D : F.Subdivision)

/-- Pull the Čech logarithms back to the subintervals and express them
in the common outer frame. -/
def boundaryLogs : BoundaryLogs t where
  n := D.n
  point := D.point
  first := D.first
  last := D.last
  ordered := D.ordered
  log i s := A.log F.inner (F.outer (D.chart i)) (ξ s) + F.adjust (D.chart i) (ξ s)
  cont i hi :=
    ((A.holomorphic F.inner (F.outer (D.chart i))).continuousOn.comp ξ.continuous.continuousOn
      (fun s hs => ⟨F.inside s, D.sub i hi s hs⟩)).add
    ((F.cont (D.chart i)).comp ξ.continuous.continuousOn (fun s hs => D.sub i hi s hs))
  exp_log i hi s hs := by
    rw [Complex.exp_add, A.exp_log _ _ _ (F.inside s) (D.sub i hi s hs)]
    exact F.transition _ _ (D.sub i hi s hs)

/-- Evaluate the integer Čech cocycle on the oriented seams. The
cyclic last term is needed even when the first and last charts agree. -/
def chernSum : ℤ :=
  (∑ i ∈ Finset.range D.n, A.chernCocycle F.inner (F.outer (D.chart i))
    (F.outer (D.chart (i + 1))) (ξ (D.point (i + 1)))) +
    A.chernCocycle F.inner (F.outer (D.chart D.n)) (F.outer (D.chart 0)) x

private theorem jump_eq_chern {m : ℤ} {j k : κ} (s : unitInterval)
    (hj : ξ s ∈ U (F.outer j)) (hk : ξ s ∈ U (F.outer k))
    (h : A.log F.inner (F.outer j) (ξ s) + F.adjust j (ξ s) -
      (A.log F.inner (F.outer k) (ξ s) + F.adjust k (ξ s)) = (m : ℂ) * period) :
    m = A.chernCocycle F.inner (F.outer j) (F.outer k) (ξ s) := by
  apply (Int.cast_injective : Function.Injective (fun n : ℤ => (n : ℂ)))
  apply mul_left_injective₀ period_ne_zero
  dsimp only
  rw [← h, A.period_mul_chernCocycle _ _ _ _ (F.inside s) hj hk, F.overlap _ _ s hj hk]
  abel

/-- The Čech evaluation computes the winding with the orientation
of `ξ`. This also proves independence of the subordinate subdivision. -/
theorem chernSum_eq_lineClutchingDegree : D.chernSum = lineClutchingDegree t := by
  rw [D.boundaryLogs.lineClutchingDegree_eq_jumpSum, BoundaryLogs.jumpSum, chernSum]
  symm
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    exact jump_eq_chern (F := F) (D.point (i + 1))
      (D.sub i h.le _ (right_mem_Icc.mpr (D.ordered i h.le)))
      (D.sub (i + 1) h _ (left_mem_Icc.mpr (D.ordered (i + 1) h)))
      (D.boundaryLogs.jump_spec i h)
  · have hj := D.sub D.n le_rfl _ (right_mem_Icc.mpr (D.ordered D.n le_rfl))
    have hk := D.sub 0 (Nat.zero_le _) _ (left_mem_Icc.mpr (D.ordered 0 (Nat.zero_le _)))
    rw [D.last, ξ.target.trans ξ.source.symm] at hj
    rw [D.first] at hk
    have h := D.boundaryLogs.closingJump_spec
    dsimp only [boundaryLogs] at h
    rw [ξ.target.trans ξ.source.symm] at h
    exact (jump_eq_chern (F := F) 0 hj hk h).trans (by rw [ξ.source])

end Subdivision
end BoundaryFrame
end LineTransitionLogs

variable {G L : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace L] [Group L] [IsTopologicalGroup L]
  [SimplyConnectedSpace L] [LocallyPathConnectedSpace G]

/-- For a character line, the integral jump sum along the common
clutching boundary evaluates the character on the principal class. -/
theorem jumpSum_eq_characterWinding
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    {a : G} (γ : Path a a) (χ : G →ₜ* ℂˣ) (A : BoundaryLogs (γ.map χ.continuous)) :
    A.jumpSum =
      characterWindingHom p cover onto χ (Additive.ofMul (clutchingCharacteristic γ)) :=
  A.lineClutchingDegree_eq_jumpSum.symm.trans
    (lineClutchingDegree_eq_characterWinding p cover onto γ χ)

/-- Character evaluation from a Čech representative on a subordinate
subdivision, without assuming a degree comparison. -/
theorem chernSum_eq_characterWinding
    (p : L →* G) (cover : IsCoveringMap p) (onto : Function.Surjective p)
    {a : G} (γ : Path a a) (χ : G →ₜ* ℂˣ)
    {S E ι κ : Type*} [TopologicalSpace S] [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E S] {U : ι → TopologicalSpace.Opens S}
    {A : LineTransitionLogs (E := E) U} {x : S} {ξ : Path x x}
    {F : A.BoundaryFrame ξ (γ.map χ.continuous) κ} (D : F.Subdivision) :
    D.chernSum =
      characterWindingHom p cover onto χ (Additive.ofMul (clutchingCharacteristic γ)) :=
  D.chernSum_eq_lineClutchingDegree.trans
    (lineClutchingDegree_eq_characterWinding p cover onto γ χ)

end NonlinearHodge.PaperGeometry.Weil
