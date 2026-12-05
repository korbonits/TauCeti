/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.PDCode.Kauffman
public import TauCeti.KnotTheory.PDCode.Planar
public import TauCeti.KnotTheory.PDCode.ResolvedCircle.Adequate

/-!
# A PD-code of the positive Hopf link

This file gives the standard two-crossing oriented PD-code of the positive Hopf link, the closure
of the braid `σ₁²`. It is the two-crossing member of the family whose three-crossing member is
`TauCeti.rightHandedTrefoilPDCode`: both crossings are positive, the over-strand leaving a crossing
arrives as the under-strand at the other, and traversing the two components reads the Gauss words
`O0, U1` and `U0, O1`.

## Main definitions

* `TauCeti.positiveHopfLinkArcPair`: the four arcs in crossing-slot coordinates.
* `TauCeti.positiveHopfLinkPDCode`: the standard two-crossing oriented PD-code.

## Main results

* `TauCeti.positiveHopfLinkPDCode_writhe`: the diagram has writhe two.
* `TauCeti.positiveHopfLinkPDCode_componentCount`: the diagram has two components.
* `TauCeti.positiveHopfLinkPDCode_stateLoopCount`: the two constant smoothings have two circles
  and the two mixed smoothings one.
* `TauCeti.positiveHopfLinkPDCode_faceCount`, `TauCeti.positiveHopfLinkPDCode_isPlanar`: the
  diagram has four faces and is planar.
* `TauCeti.positiveHopfLinkPDCode_isAAdequate`, `TauCeti.positiveHopfLinkPDCode_isBAdequate`:
  the diagram is both A-adequate and B-adequate.

## References

* W. B. R. Lickorish, *An Introduction to Knot Theory*, Springer GTM 175 (1997), Chapters 1
  and 5.
* D. Bar-Natan, *On Khovanov's categorification of the Jones polynomial*,
  Algebr. Geom. Topol. 2 (2002), §3.
-/

public section

namespace TauCeti

open Equiv Equiv.Perm

/-- The four arcs of the standard positive Hopf link diagram, expressed directly on
crossing-slot pairs. -/
def positiveHopfLinkArcPair : PerfectMatching (Fin 2 × Fin 4) :=
  PerfectMatching.mk
    (Equiv.swap (0, 2) (1, 1) * Equiv.swap (1, 3) (0, 0) *
      Equiv.swap (0, 3) (1, 0) * Equiv.swap (1, 2) (0, 1))
    (by decide) (by decide)

/-- The four arcs paired by `positiveHopfLinkArcPair`, stated in both directions so that the
partner of each of the eight crossing slots is available to `simp`. -/
@[simp]
theorem positiveHopfLinkArcPair_pairs :
    positiveHopfLinkArcPair.val (0, 2) = (1, 1) ∧
      positiveHopfLinkArcPair.val (1, 1) = (0, 2) ∧
      positiveHopfLinkArcPair.val (1, 3) = (0, 0) ∧
      positiveHopfLinkArcPair.val (0, 0) = (1, 3) ∧
      positiveHopfLinkArcPair.val (0, 3) = (1, 0) ∧
      positiveHopfLinkArcPair.val (1, 0) = (0, 3) ∧
      positiveHopfLinkArcPair.val (1, 2) = (0, 1) ∧
      positiveHopfLinkArcPair.val (0, 1) = (1, 2) := by
  simp [positiveHopfLinkArcPair, PerfectMatching.val_mk, Equiv.swap_apply_def]

/-- The slot matching transported to the eight finite half-edge labels used by `PDCode`. -/
private def hopfEdgePair : PerfectMatching (Fin 8) :=
  PerfectMatching.congr (PDCode.crossingSlotEquiv 2) positiveHopfLinkArcPair

private theorem hopfSlotPair_orientation (p : Fin 2 × Fin 4) :
    decide (2 ≤ (positiveHopfLinkArcPair.val p).2.val) = !decide (2 ≤ p.2.val) := by
  rcases p with ⟨i, slot⟩
  fin_cases i <;> fin_cases slot <;>
    simp [positiveHopfLinkArcPair, PerfectMatching.val_mk, Equiv.swap_apply_def]

/-- The standard two-crossing oriented PD-code of the positive Hopf link. Crossing slots are
numbered consecutively, slots zero and two form the over-strand, and slots two and three point out
of each crossing. The arc matching gives the Gauss words `O0, U1` and `U0, O1` of the two
components. -/
def positiveHopfLinkPDCode : OrientedPDCode 2 where
  halfEdge := 1
  edgePair := hopfEdgePair
  crossinglessComponentCount := 0
  overPair := fun _ => false
  orientation := fun h => decide (2 ≤ h.val % 4)
  orientation_edgePair := by
    intro h
    let p := (PDCode.crossingSlotEquiv 2).symm h
    have hp : h = PDCode.crossingSlotEquiv 2 p :=
      ((PDCode.crossingSlotEquiv 2).apply_symm_apply h).symm
    rw [hp]
    rw [hopfEdgePair, PerfectMatching.congr_val_apply_apply,
      PDCode.crossingSlotEquiv_apply_val_mod_four, PDCode.crossingSlotEquiv_apply_val_mod_four]
    exact hopfSlotPair_orientation p
  orientation_oppositeCrossingSlot := by
    intro i slot
    rw [one_apply, one_apply, PDCode.crossingSlotEquiv_apply_val_mod_four,
      PDCode.crossingSlotEquiv_apply_val_mod_four, ← decide_not]
    exact Bool.decide_congr (PDCode.two_le_oppositeCrossingSlot_val_iff slot)
  crossinglessComponents := 0
  card_crossinglessComponents := rfl

/-- The Hopf link code numbers half-edges consecutively by their crossing slots. -/
@[simp]
theorem positiveHopfLinkPDCode_halfEdge : positiveHopfLinkPDCode.halfEdge = 1 :=
  (rfl)

/-- The Hopf link code has no crossing-free component. -/
@[simp]
theorem positiveHopfLinkPDCode_crossinglessComponentCount :
    positiveHopfLinkPDCode.crossinglessComponentCount = 0 :=
  (rfl)

/-- Slots zero and two form the over-strand at each crossing of the Hopf link code. -/
@[simp]
theorem positiveHopfLinkPDCode_overPair (i : Fin 2) :
    positiveHopfLinkPDCode.overPair i = false :=
  (rfl)

/-- The arc partner of a crossing slot is the partner prescribed by
`positiveHopfLinkArcPair`. -/
@[simp]
theorem positiveHopfLinkPDCode_edgePair_apply (i : Fin 2) (slot : Fin 4) :
    positiveHopfLinkPDCode.edgePair.val (PDCode.crossingSlotEquiv 2 (i, slot)) =
      PDCode.crossingSlotEquiv 2 (positiveHopfLinkArcPair.val (i, slot)) := by
  simp only [positiveHopfLinkPDCode]
  rw [hopfEdgePair, PerfectMatching.congr_val_apply_apply]

/-- At every crossing, slots zero and one point into the crossing while slots two and three point
out of it. -/
@[simp]
theorem positiveHopfLinkPDCode_orientation_crossing (i : Fin 2) (slot : Fin 4) :
    positiveHopfLinkPDCode.orientation (PDCode.crossingSlotEquiv 2 (i, slot)) =
      decide (2 ≤ slot.val) := by
  simp only [positiveHopfLinkPDCode]
  rw [PDCode.crossingSlotEquiv_apply_val_mod_four]

/-- Both crossings of the positive Hopf link PD-code are positive. -/
@[simp]
theorem positiveHopfLinkPDCode_crossingSign (i : Fin 2) :
    positiveHopfLinkPDCode.crossingSign i = 1 := by
  apply (OrientedPDCode.crossingSign_eq_one_iff _ _).mpr
  simp only [PDCode.crossing_apply, positiveHopfLinkPDCode_halfEdge,
    one_apply, positiveHopfLinkPDCode_overPair]
  rw [positiveHopfLinkPDCode_orientation_crossing,
    positiveHopfLinkPDCode_orientation_crossing]
  decide

/-- The standard positive Hopf link diagram has writhe two. -/
@[simp]
theorem positiveHopfLinkPDCode_writhe : positiveHopfLinkPDCode.writhe = 2 := by
  rw [OrientedPDCode.writhe_def]
  simp

private theorem positiveHopfLinkPDCode_smoothingChoice (s : Fin 2 → Bool) :
    positiveHopfLinkPDCode.toPDCode.smoothingChoice s = fun i ↦ !(s i) := by
  funext i
  cases hs : s i <;> simp [hs]

private theorem positiveHopfLinkPDCode_statePerm (s : Fin 2 → Bool) :
    positiveHopfLinkPDCode.toPDCode.statePerm s =
      (PDCode.crossingSlotEquiv 2).permCongr
        ((Equiv.prodCongrRight fun i : Fin 2 ↦ PDCode.slotSmoothing (!(s i))) *
          positiveHopfLinkArcPair.val) := by
  rw [PDCode.statePerm_def, PDCode.smoothingTurn_def,
    positiveHopfLinkPDCode_smoothingChoice]
  simp [positiveHopfLinkPDCode, hopfEdgePair, PerfectMatching.congr_val,
    ← Equiv.permCongr_mul]

private theorem hopfSlotSmoothing (b₀ b₁ : Bool) :
    (fun i : Fin 2 ↦ PDCode.slotSmoothing (!(![b₀, b₁] i))) =
      ![PDCode.slotSmoothing (!b₀), PDCode.slotSmoothing (!b₁)] := by
  funext i
  fin_cases i <;> rfl

private def hopfStateForest (b₀ b₁ : Bool) : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  match b₀, b₁ with
  | false, false => [((0, 1), (1, 3)), ((0, 0), (1, 2)), ((0, 3), (1, 1)), ((0, 2), (1, 0))]
  | false, true =>
      [((0, 3), (1, 3)), ((0, 2), (1, 2)), ((0, 1), (1, 1)), ((0, 0), (1, 0)),
        ((0, 1), (0, 3)), ((0, 0), (0, 2))]
  | true, false =>
      [((0, 1), (1, 3)), ((0, 0), (1, 2)), ((0, 3), (1, 1)), ((0, 2), (1, 0)),
        ((0, 1), (0, 3)), ((0, 0), (0, 2))]
  | true, true => [((0, 3), (1, 3)), ((0, 2), (1, 2)), ((0, 1), (1, 1)), ((0, 0), (1, 0))]

private theorem hopfStateForest_isForest (b₀ b₁ : Bool) :
    (hopfStateForest b₀ b₁).IsSwapForest := by
  cases b₀ <;> cases b₁ <;> simp [hopfStateForest, Equiv.swap_apply_def]

private theorem hopfStatePerm_eq_prod_swap (b₀ b₁ : Bool) :
    (Equiv.prodCongrRight ![PDCode.slotSmoothing (!b₀), PDCode.slotSmoothing (!b₁)]) *
        positiveHopfLinkArcPair.val =
      ((hopfStateForest b₀ b₁).reverse.map (Function.uncurry Equiv.swap)).prod := by
  cases b₀ <;> cases b₁ <;>
    simp only [Bool.not_false, Bool.not_true, PDCode.slotSmoothing_false,
      PDCode.slotSmoothing_true, positiveHopfLinkArcPair, PerfectMatching.val_mk,
      hopfStateForest] <;>
    decide

private theorem hopfStateForest_orbitCount (b₀ b₁ : Bool) :
    orbitCount ((hopfStateForest b₀ b₁).reverse.map (Function.uncurry Equiv.swap)).prod +
      (hopfStateForest b₀ b₁).length = 8 := by
  simpa using (hopfStateForest_isForest b₀ b₁).orbitCount_add_length

private def hopfComponentForest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  [((0, 2), (1, 3)), ((0, 3), (1, 2)), ((0, 0), (1, 1)), ((0, 1), (1, 0))]

private theorem hopfComponentForest_isForest : hopfComponentForest.IsSwapForest := by
  simp [hopfComponentForest, Equiv.swap_apply_def]

private theorem hopfComponentSlotPerm_eq_prod_swap :
    (Equiv.prodCongr (Equiv.refl (Fin 2)) PDCode.oppositeCrossingSlot) *
      positiveHopfLinkArcPair.val =
      (hopfComponentForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
  rw [PDCode.oppositeCrossingSlot_eq_swap_mul_swap]
  apply Equiv.ext
  rintro ⟨i, slot⟩
  fin_cases i <;> fin_cases slot <;>
    simp [positiveHopfLinkArcPair,
      PerfectMatching.val_mk, hopfComponentForest, Equiv.swap_apply_def]

private theorem hopfComponentPerm_eq_prod_swap :
    positiveHopfLinkPDCode.toPDCode.componentPerm =
      (PDCode.crossingSlotEquiv 2).permCongr
        (hopfComponentForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
  rw [PDCode.componentPerm_def, PDCode.crossingTurn_def]
  simp [positiveHopfLinkPDCode, hopfEdgePair, PerfectMatching.congr_val,
    hopfComponentSlotPerm_eq_prod_swap, ← Equiv.permCongr_mul]

/-- The standard positive Hopf link PD-code represents two link components. -/
@[simp]
theorem positiveHopfLinkPDCode_componentCount :
    positiveHopfLinkPDCode.toPDCode.componentCount = 2 := by
  rw [PDCode.componentCount_eq, PDCode.crossingComponentCount_def,
    hopfComponentPerm_eq_prod_swap, Equiv.orbitCount_permCongr,
    positiveHopfLinkPDCode_crossinglessComponentCount]
  have hcount := hopfComponentForest_isForest.orbitCount_add_length
  norm_num [hopfComponentForest] at hcount ⊢
  omega

/-- The number of circles of each of the four smoothings of the standard positive Hopf link
diagram. -/
theorem positiveHopfLinkPDCode_stateLoopCount (b₀ b₁ : Bool) :
    positiveHopfLinkPDCode.toPDCode.stateLoopCount ![b₀, b₁] = if b₀ = b₁ then 2 else 1 := by
  have hcount := hopfStateForest_orbitCount b₀ b₁
  cases b₀ <;> cases b₁ <;>
    rw [PDCode.stateLoopCount_def, positiveHopfLinkPDCode_statePerm,
      hopfSlotSmoothing, Equiv.orbitCount_permCongr,
      positiveHopfLinkPDCode_crossinglessComponentCount] <;>
    rw [hopfStatePerm_eq_prod_swap] <;>
    norm_num [hopfStateForest] at hcount ⊢ <;>
    omega

/-- **The standard positive Hopf link diagram is A-adequate**: its all-A smoothing has two
circles, and changing either crossing merges them. -/
theorem positiveHopfLinkPDCode_isAAdequate :
    positiveHopfLinkPDCode.toPDCode.IsAAdequate := by
  rw [PDCode.isAAdequate_iff]
  intro c
  have h (v : Fin 2 → Bool) : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [h (Function.update _ c _), h fun _ ↦ _, positiveHopfLinkPDCode_stateLoopCount,
    positiveHopfLinkPDCode_stateLoopCount]
  fin_cases c <;> rfl

/-- **The standard positive Hopf link diagram is B-adequate**: its all-B smoothing has two
circles, and changing either crossing merges them. -/
theorem positiveHopfLinkPDCode_isBAdequate :
    positiveHopfLinkPDCode.toPDCode.IsBAdequate := by
  rw [PDCode.isBAdequate_iff]
  intro c
  have h (v : Fin 2 → Bool) : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [h (Function.update _ c _), h fun _ ↦ _, positiveHopfLinkPDCode_stateLoopCount,
    positiveHopfLinkPDCode_stateLoopCount]
  fin_cases c <;> rfl

private def hopfFaceForest : List ((Fin 2 × Fin 4) × (Fin 2 × Fin 4)) :=
  [((0, 3), (1, 3)), ((0, 0), (1, 2)), ((0, 1), (1, 1)), ((0, 2), (1, 0))]

private theorem hopfFaceForest_isForest : hopfFaceForest.IsSwapForest := by
  simp [hopfFaceForest, Equiv.swap_apply_def]

private theorem hopfFacePerm_eq_prod_swap :
    positiveHopfLinkPDCode.toPDCode.facePerm =
      (PDCode.crossingSlotEquiv 2).permCongr
        (hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
  have hslot : positiveHopfLinkArcPair.val * (Equiv.prodCongrRight fun _ : Fin 2 ↦ finRotate 4) =
      (hopfFaceForest.reverse.map (Function.uncurry Equiv.swap)).prod := by
    simp only [positiveHopfLinkArcPair, PerfectMatching.val_mk, hopfFaceForest]
    decide
  rw [PDCode.facePerm_def, PDCode.crossingRotation_def, ← hslot]
  simp [positiveHopfLinkPDCode, hopfEdgePair, PerfectMatching.congr_val, ← Equiv.permCongr_mul]

/-- The standard positive Hopf link diagram has four faces: the two bigons between the crossings,
the inner region of one component and the outer region. -/
@[simp]
theorem positiveHopfLinkPDCode_faceCount : positiveHopfLinkPDCode.toPDCode.faceCount = 4 := by
  rw [PDCode.faceCount_def, hopfFacePerm_eq_prod_swap, Equiv.orbitCount_permCongr]
  have hcount := hopfFaceForest_isForest.orbitCount_add_length
  norm_num [hopfFaceForest] at hcount ⊢
  omega

/-- The underlying graph of the standard positive Hopf link diagram is connected. -/
theorem positiveHopfLinkPDCode_isConnected :
    positiveHopfLinkPDCode.toPDCode.toPermutationTriple.IsConnected := by
  refine PermutationTriple.isConnected_iff.mpr ⟨by decide, ⟨fun x y ↦ ?_⟩⟩
  set D := positiveHopfLinkPDCode.toPDCode
  set G := D.toPermutationTriple.monodromyGroup
  set S := MulAction.orbit G (PDCode.crossingSlotEquiv 2 ((0 : Fin 2), (0 : Fin 4)))
  have hrot (i : Fin 2) (slot : Fin 4) (h : PDCode.crossingSlotEquiv 2 (i, slot) ∈ S) :
      PDCode.crossingSlotEquiv 2 (i, slot + 1) ∈ S := by
    have h' := MulAction.mem_orbit_of_mem_orbit
      (⟨D.crossingRotation, D.crossingRotation_mem_monodromyGroup⟩ : G) h
    have hcross := D.crossingRotation_crossing i slot
    rw [show D.halfEdge = 1 from rfl, one_apply, PDCode.crossing_apply,
      show D.halfEdge = 1 from rfl, one_apply] at hcross
    rwa [Subgroup.mk_smul, Perm.smul_def, hcross] at h'
  have hmem (p : Fin 2 × Fin 4) : PDCode.crossingSlotEquiv 2 p ∈ S := by
    have h00 : PDCode.crossingSlotEquiv 2 ((0 : Fin 2), (0 : Fin 4)) ∈ S :=
      MulAction.mem_orbit_self _
    have h01 : PDCode.crossingSlotEquiv 2 ((0 : Fin 2), (1 : Fin 4)) ∈ S := hrot 0 0 h00
    have h02 : PDCode.crossingSlotEquiv 2 ((0 : Fin 2), (2 : Fin 4)) ∈ S := hrot 0 1 h01
    have h03 : PDCode.crossingSlotEquiv 2 ((0 : Fin 2), (3 : Fin 4)) ∈ S := hrot 0 2 h02
    have h11 : PDCode.crossingSlotEquiv 2 ((1 : Fin 2), (1 : Fin 4)) ∈ S := by
      have h' := MulAction.mem_orbit_of_mem_orbit
        (⟨D.edgePair.val, D.edgePair_mem_monodromyGroup⟩ : G) h02
      rwa [Subgroup.mk_smul, Perm.smul_def, positiveHopfLinkPDCode_edgePair_apply,
        positiveHopfLinkArcPair_pairs.1] at h'
    have h12 : PDCode.crossingSlotEquiv 2 ((1 : Fin 2), (2 : Fin 4)) ∈ S := hrot 1 1 h11
    have h13 : PDCode.crossingSlotEquiv 2 ((1 : Fin 2), (3 : Fin 4)) ∈ S := hrot 1 2 h12
    have h10 : PDCode.crossingSlotEquiv 2 ((1 : Fin 2), (0 : Fin 4)) ∈ S := hrot 1 3 h13
    rcases p with ⟨i, slot⟩
    fin_cases i <;> fin_cases slot <;> assumption
  obtain ⟨p, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective x
  obtain ⟨q, rfl⟩ := (PDCode.crossingSlotEquiv 2).surjective y
  have hq : PDCode.crossingSlotEquiv 2 q ∈ MulAction.orbit G (PDCode.crossingSlotEquiv 2 p) := by
    rw [MulAction.orbit_eq_iff.mpr (hmem p)]
    exact hmem q
  exact hq

/-- **The standard positive Hopf link diagram is planar.** -/
@[simp]
theorem positiveHopfLinkPDCode_isPlanar : positiveHopfLinkPDCode.toPDCode.IsPlanar := by
  rw [PDCode.isPlanar_iff_faceCount_eq_of_isConnected positiveHopfLinkPDCode_isConnected,
    positiveHopfLinkPDCode_faceCount]

end TauCeti
