import Scale8x2
namespace RecordPacking.Thin
open Finset Short Short.Fixed.Frontier
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000

theorem stripe8_796 : Region roster8 8 796 2 := by
  apply twig (by decide) (by decide) (by decide) [7969] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_7969

theorem stripe8_7975 : Region roster8 8 7975 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_797799 : Region roster8 8 797799 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79779 : Region roster8 8 79779 4 := by
  apply twig (by decide) (by decide) (by decide) [797799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_797799

theorem stripe8_7977 : Region roster8 8 7977 3 := by
  apply twig (by decide) (by decide) (by decide) [79779] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_79779

theorem stripe8_797899 : Region roster8 8 797899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79789 : Region roster8 8 79789 4 := by
  apply twig (by decide) (by decide) (by decide) [797899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_797899

theorem stripe8_7978 : Region roster8 8 7978 3 := by
  apply twig (by decide) (by decide) (by decide) [79789] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_79789

theorem stripe8_797979 : Region roster8 8 797979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79797 : Region roster8 8 79797 4 := by
  apply twig (by decide) (by decide) (by decide) [797979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_797979

theorem stripe8_797989 : Region roster8 8 797989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79798 : Region roster8 8 79798 4 := by
  apply twig (by decide) (by decide) (by decide) [797989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_797989

theorem stripe8_797997 : Region roster8 8 797997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_797998 : Region roster8 8 797998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_797999 : Region roster8 8 797999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79799 : Region roster8 8 79799 4 := by
  apply twig (by decide) (by decide) (by decide) [797997,797998,797999] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_797997
  · exact stripe8_797998
  · exact stripe8_797999

theorem stripe8_7979 : Region roster8 8 7979 3 := by
  apply twig (by decide) (by decide) (by decide) [79797,79798,79799] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl
  · exact stripe8_79797
  · exact stripe8_79798
  · exact stripe8_79799

theorem stripe8_797 : Region roster8 8 797 2 := by
  apply twig (by decide) (by decide) (by decide) [7975,7977,7978,7979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl|rfl|rfl|rfl
  · exact stripe8_7975
  · exact stripe8_7977
  · exact stripe8_7978
  · exact stripe8_7979

theorem stripe8_7987 : Region roster8 8 7987 3 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_798899 : Region roster8 8 798899 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79889 : Region roster8 8 79889 4 := by
  apply twig (by decide) (by decide) (by decide) [798899] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_798899

theorem stripe8_7988 : Region roster8 8 7988 3 := by
  apply twig (by decide) (by decide) (by decide) [79889] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_79889

theorem stripe8_798979 : Region roster8 8 798979 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79897 : Region roster8 8 79897 4 := by
  apply twig (by decide) (by decide) (by decide) [798979] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_798979

theorem stripe8_798989 : Region roster8 8 798989 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_79898 : Region roster8 8 79898 4 := by
  apply twig (by decide) (by decide) (by decide) [798989] (by decide +kernel)
  intro u hu
  simp at hu
  rcases hu with rfl
  · exact stripe8_798989

theorem stripe8_798997 : Region roster8 8 798997 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_798998 : Region roster8 8 798998 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

theorem stripe8_798999 : Region roster8 8 798999 5 := 
  screen_ok (by decide) (by decide) (by decide) (by decide +kernel)

#print axioms stripe8_798999
end RecordPacking.Thin
